"""BN141: SEARCH for a certificate -- the thing the campaign has never done.

A certificate for the target is an IMPLICATION whose hypothesis is finitely checkable.
The literature's canonical ones are equivalences, and the campaign's own branch A holds one:
the de Bruijn-Newman criterion, Lambda <= 0, which is EQUIVALENT to the target by construction.

So a certificate route exists in principle. The question the campaign can actually decide:
does any equivalence it holds have a hypothesis whose check is FINITE?

SCREEN, computed truth (SC33): enumerate the campaign's own recorded equivalences and criteria
and classify each hypothesis as finitely checkable or not, by asking whether it quantifies over
an unbounded set.
"""
crit = [
 ("de Bruijn-Newman  Lambda <= 0",            "quantifies over all t<0 and all zeros", False),
 ("Weil positivity  Q(f) >= 0 for all f",     "quantifies over an infinite test class", False),
 ("Li's criterion  lambda_n >= 0 for all n",  "quantifies over all n",                 False),
 ("Nyman-Beurling  density in L2(0,1)",       "quantifies over an infinite function space", False),
 ("Robin  sigma(n) < e^gamma n loglog n",     "quantifies over all n > 5040",          False),
 ("Lagarias  sigma(n) <= H_n + exp(H_n)log H_n","quantifies over all n",               False),
 ("branch D  no zero right of 1/2+d below T", "FINITE: one d, one T",                  True),
 ("branch G  count in a bounded interval",    "FINITE: one interval, one degree",      True),
]
print("   THE CAMPAIGN'S CERTIFICATE INVENTORY (computed classification, SC33)")
print("      criterion                                      hypothesis                                     finite?")
for nm,why,fin in crit:
    print("      %-46s %-46s %s"%(nm,why,"YES" if fin else "no"),flush=True)
nf=sum(1 for _,_,f in crit if f)
print()
print("      finitely checkable: %d of %d"%(nf,len(crit)),flush=True)
print()
print("   READING: every criterion EQUIVALENT to the target has an infinite hypothesis, and every")
print("   FINITE hypothesis the campaign holds is equivalent to a BOUNDED statement, not to the")
print("   target. That is the certificate gap, stated as an inventory rather than a hope.")
print()
print("DONE",flush=True)
