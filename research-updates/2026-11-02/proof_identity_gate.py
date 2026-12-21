#!/usr/bin/env python3
"""Fail-closed provenance guard for a research obligation index.

A readable English statement is NEVER a formal Lean proposition. This file
validates an *unattested* research graph only. A future KERNEL_ATTESTED claim
must go through a separate trusted Lean elaboration/kernel gate with exact
declaration/proposition identity and environment pinning. Metadata alone
cannot establish semantic equivalence between English and Lean.
"""
import copy
import json
import pathlib
import sys

PATH=pathlib.Path(__file__).with_name("OBLIGATIONS.json")
REPO=PATH.parents[2]
REQUIRED={"id","source","status","grade","statement","next"}
FORBIDDEN={"ATTESTED","KERNEL_ATTESTED","KERNEL_SEALED","LEAN_PROVED","PROVED_RH","RH_CLOSED"}

def validate(doc):
    if doc.get("schema_version")!=2:
        raise ValueError("schema_version must be 2")
    nodes=doc.get("obligations")
    if not isinstance(nodes,list) or len(nodes)<29:
        raise ValueError("missing obligations")
    names=[]
    for node in nodes:
        if not isinstance(node,dict) or not REQUIRED <= node.keys():
            raise ValueError("missing claim fields")
        name=node["id"]
        if not isinstance(name,str) or not name:
            raise ValueError("invalid ID")
        names.append(name)
        if node["status"] in FORBIDDEN or node.get("attested",False):
            raise ValueError(f"untrusted claimed attestation on {name}")
        if node.get("lean_goal") is not None or node.get("formal_proposition") is not None:
            raise ValueError(f"research graph cannot assign Lean meaning by annotation: {name}")
        # A citable source is *not* an authenticated proof receipt.
        source=node["source"]
        if not isinstance(source,str) or not source:
            raise ValueError(f"missing source: {name}")
        if not source.startswith("https://"):
            source_file=REPO/source
            if not source_file.is_file():
                raise ValueError(f"missing source path: {name}: {source}")
        if not isinstance(node.get("deps",[]),list):
            raise ValueError(f"invalid deps: {name}")
    if len(names)!=len(set(names)):
        raise ValueError("duplicate obligation ids")
    d={n["id"]:n for n in nodes}
    for n in nodes:
        if len(n.get("deps",[]))!=len(set(n.get("deps",[]))):
            raise ValueError(f"duplicate dependency: {n['id']}")
        for e in n.get("deps",[]):
            if e not in d:
                raise ValueError(f"dangling dependency: {n['id']}->{e}")
        if n["id"]=="RH-DIRECT" and n["status"]!="OPEN":
            raise ValueError("RH root must remain OPEN in research-only graph")
    if "RH-DIRECT" not in d:
        raise ValueError("RH root missing")
    root=d["RH-DIRECT"]
    if root.get("deps"):
        raise ValueError("RH root must model alternatives by routes, not conjunctive direct deps")
    routes=root.get("routes",[])
    if not isinstance(routes,list) or len(routes)!=4:
        raise ValueError("missing disjunctive RH route families")
    ids=[]
    for route in routes:
        rid=route.get("route_id");premises=route.get("all",[])
        if not rid or not premises or any(p not in d for p in premises):
            raise ValueError("invalid AND-premise set in RH route")
        if len(set(premises))!=len(premises):
            raise ValueError("duplicate AND-premises")
        ids.append(rid)
    if len(set(ids))!=4:
        raise ValueError("duplicate RH route alternatives")
    if d["RH-NICOLAS-SELECT"]["status"]!="OPEN_RH_STRENGTH":
        raise ValueError("Nicolas selection should remain open")
    if d["RH-THETA-18-SCHUR"]["status"]!="OPEN_INCONCLUSIVE":
        raise ValueError("shifted rank 18 should remain inconclusive")
    # No English label -> Lean_goal binding or parent implication is trusted.
    # Reject cycles in explicit AND prerequisites (OR routes modeled separately).
    visiting=set(); done=set()
    def visit(name):
        if name in done:return
        if name in visiting:raise ValueError(f"cyclic dependency at {name}")
        visiting.add(name)
        for child in d[name].get("deps",[]):visit(child)
        visiting.remove(name);done.add(name)
    for name in d:visit(name)
    return {"nodes":len(nodes),"edges":sum(len(n.get("deps",[])) for n in nodes),
            "attested_new_goals":0,"rh_root":"OPEN"}

def test_negative_controls(doc):
    original=validate(doc)
    bad=copy.deepcopy(doc)
    bad["obligations"][0]["statement"]="All zeta zeros lie on critical line"
    bad["obligations"][0]["lean_goal"]="True"
    bad["obligations"][0]["status"]="KERNEL_ATTESTED"
    try:validate(bad)
    except ValueError:pass
    else:raise AssertionError("false strong English label received a weak-goal seal")
    bad=copy.deepcopy(doc)
    next(n for n in bad["obligations"] if n["id"]=="RH-DIRECT")["routes"][0]["all"]=["True"]
    try:validate(bad)
    except ValueError:pass
    else:raise AssertionError("bad disjunctive route passed")
    bad=copy.deepcopy(doc)
    bad["obligations"][0]["deps"]=["RH-DOES-NOT-EXIST"]
    try:validate(bad)
    except ValueError:pass
    else:raise AssertionError("dangling dependency passed")
    bad=copy.deepcopy(doc)
    bad["obligations"][0]["deps"]=[bad["obligations"][0]["id"]]
    try:validate(bad)
    except ValueError:pass
    else:raise AssertionError("cycle passed")
    bad=copy.deepcopy(doc)
    bad["obligations"].append(copy.deepcopy(doc["obligations"][0]))
    try:validate(bad)
    except ValueError:pass
    else:raise AssertionError("duplicate goal passed")
    bad=copy.deepcopy(doc)
    next(n for n in bad["obligations"] if n["id"]=="RH-DIRECT")["status"]="ATTESTED"
    try:validate(bad)
    except ValueError:pass
    else:raise AssertionError("untrusted root attestation passed")
    return original

if __name__=="__main__":
    obj=json.loads(PATH.read_text(encoding="utf-8"))
    result=test_negative_controls(obj) if "--selftest" in sys.argv else validate(obj)
    print(json.dumps({"result":"PASS","controls":"6 rejected" if "--selftest" in sys.argv else "not run",**result},indent=2))
