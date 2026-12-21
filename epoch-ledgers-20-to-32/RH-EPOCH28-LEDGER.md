# RH epoch 28 — the escape clause, opened and sealed shut in three rounds

Epoch 27 proved that **every symmetric witness** responds to a violation only at second order, and
named its own escape: a witness that is **not** a symmetric function of the roots. Epoch 28 opened
on that clause and on nothing else.

## The escape is real — on the model

An order-dependent functional weights the k-th sorted root by `w_k`. Screened symbolically before
any probe was written, per the round-45 law (`branchF_order_functional.py` / `.out.txt`):

    s          real F      complex F   |diff|     predicted (w'-w)s
    0.1        9.1         9.0         0.1        0.1
    0.01       9.01        9.0         0.01       0.01
    0.001      9.001       9.0         0.001      0.001
    0.0001     9.0001      9.0         0.0001     0.0001
    0.00001    9.00001     9.0         1.0e-5     1.0e-5

    control, equal weights:   |diff| = 0.0 exactly, at every s

**First order** — beating the second-order floor that closed five instruments. And the control
proves the escape is the **ordering** itself, not the weight values: make the weights equal and
the response is exactly zero.

## And dead on the object

The object supplies one ordering without locating zeros: **height**. A violating pair sits at
`1/2 ± d + iγ` — **the same height**, verified directly (`branchF_object_ordering.py` / `.out.txt`):

    distinct weights   d=1e-2 → 0.01,  d=1e-4 → 1e-4,  d=1e-6 → 1e-6    order exactly 1.0
    SAME weight        0.0             0.0             0.0
    the pair's two members share a height: True

A height tie forces **equal weights**, and equal weights give exactly zero. Kernel-sealed
(`rh-equal-weights-annihilate-133`):

> `w₁(c+d) + w₂(c−d) − (w₁+w₂)c = (w₁ − w₂)d`

The entire first-order signal is the **weight difference**. An ordering that cannot tell the pair's
two members apart annihilates it identically. The only ordering that *does* separate them is by
**real part** — the quantity under test.

## Two seals now cover the whole witness space

- **symmetric witnesses** — respond only at second order (`rh-pairs-agree-to-first-order-132`)
- **order-dependent witnesses** — respond at first order only through a weight difference the
  object cannot supply (`rh-equal-weights-annihilate-133`)

Six epochs of searching for an instrument are now bounded by two identities, each three lines long.
The campaign knows the **shape** of its wall, not merely that it has one.

## Outside both seals: a discrete witness, refused and then explained

Both seals concern **magnitudes** of functionals of the zeros. A quantity that is not a magnitude
escapes them by construction. The sign-change count of `H` on the real axis is one
(`branchG_discrete_witness.py` / `.out.txt`) — a real pair gives two extra crossings, a conjugate
pair gives none:

    s          0.5   0.1   0.01   0.001   0.0001   0.00001
    real       6     6     6      6       6        6
    complex    4     4     4      4       4        4

Perfect separation at every margin. **The campaign refused its own result.** At the finest
separation the scan's step is 0.003 while the feature is 2e-5 — **150x too coarse** to resolve it,
so a perfect table could not be explained by the stated resolution (SA16).

**Law: a probe prints the ratio of its resolution to the feature it claims to resolve — a clean
separating table is most seductive exactly when it is an artifact.**

The audit (`branchG_resolution_audit.py` / `.out.txt`), with the ratio printed and the crossing
*locations* listed:

    s          2s        step/2s    real   complex
    0.5        1.0       0.003      6      4
    0.01       0.02      0.15       6      4
    0.0001     0.0002    15.0       6      4
    0.00001    2.0e-5    150.0      6      4

    at s=1e-5, real crossings at: 2.381, 3.701, 5.000, 5.003, 5.444, 6.041
    base roots at:                2.3796,  3.6996,        5.4423, 6.0392

The two extra crossings sit at **5.000 and 5.003 — one grid step apart**, with the planted roots
at `5 ± 1e-5` between those samples. **The count is real**, and it works because the scan's origin
happens to place a sample exactly at 5. The refusal was correct; its stated reason was not.

So the discrete witness genuinely escapes both identities — and is bound instead by **resolution**,
needing a sample inside a window `2s` wide. It lands squarely under the cost dichotomy that already
closed branch E.

## A witness needing no sample in the window — and the boundedness law firing again

The grid requirement came from *sampling*. A **Sturm remainder chain** counts real roots in an
interval from **endpoint evaluations only** (`branchG_endpoint_witness.py` / `.out.txt`):

    s          0.5   0.01   1e-4   1e-6   1e-8
    real       3     3      3      3      3
    complex    1     1      1      1      1
    evals      14    14     14     14     14      <- constant
    grid step
    it avoids  1.0   0.02   2e-4   2e-6   2e-8

Separation held at every margin with the cost **constant**. For the first time in 28 epochs the
campaign had an instrument escaping all three sealed regions at once — discrete rather than a
magnitude, weightless rather than ordered, endpoint-evaluated rather than sampled.

It was declared **bounded up to 1e-8**, with its three untested axes named. Pushing all three past
failure (`branchG_three_axes.py` / `.out.txt`), one variable per arm:

    MARGIN (n=6, 50 digits)      1e-8 ✓   1e-12 ✓   1e-16 ✓   1e-24 ✗   1e-40 ✗
    SIZE   (s=1e-8, 50 digits)   n=6 ✓    n=10 ✓    n=16 ✓    n=24 ✓    n=32 ✓
                                 chain length 7, 11, 17, 25, 33  =  n+1 exactly
    PRECISION (n=16, s=1e-8)     50 ✓     30 ✓      20 ✗      15 ✗      10 ✗

**RR62.** The margin-independence claim is half true. The **chain length** is exactly `n+1` and
never moves with the margin. The **precision** does move — 30 digits suffice where 20 fail. So the
instrument splits its cost exactly as epoch 27's decider did: a count that is bounded, a precision
that is not.

Cost: **linear in the size, growing in precision as the margin falls.** The mildest joint law the
campaign has measured, and still unbounded — so the sealed dichotomy binds it like every instrument
before it.

## The predicate was testing the wrong thing — twice

Measuring the precision law gave a **non-monotone** table (`branchG_precision_void.py` /
`.out.txt`): 8 digits at 1e-4, **18** at 1e-6, then 8 again at every finer margin. A requirement
that *falls* as the margin shrinks is backwards, and the campaign refused it.

The cause: the predicate declared separation when the two counts **differed**, never checking
either was **correct**. Kernel-sealed (`rh-difference-is-not-correctness-135`, **sixth empty axiom
footprint**): two values can differ while both are wrong. **Law: a separation predicate checks
correctness, not difference.**

Rebuilt against the true counts, known by construction (`branchG_correctness.py` / `.out.txt`):

    margin     10 digits   20   30   50      (true counts printed on every row)
    1e-4       wrong       ok   ok   ok
    1e-8       ok          wrong ok  ok
    1e-12      ok          wrong wrong ok
    1e-16      ok          ok   wrong ok

**Correctness is not monotone in precision** — right at 10 digits, wrong at 30. So there is no
minimum precision to measure. The first non-monotonicity was the predicate; **this one is the
instrument** — the known instability of remainder chains in inexact arithmetic, arriving as a
measurement.

## Exact arithmetic: the campaign's first reliable instrument

Run the same chain over **exact rationals** (`branchG_exact.py` / `.out.txt`), where it is stable
by construction:

    margin      got r/c   true r/c   correct   max coeff bits
    1e-4        3/1       3/1        YES       11093
    1e-8        3/1       3/1        YES       17247
    1e-12       3/1       3/1        YES       23240
    1e-16       3/1       3/1        YES       28896
    1e-20       3/1       3/1        YES       34695

**Correct at every margin, no tuning, no grid, zero arithmetic error.** The only growing cost is
coefficient length, rising ~6000 bits per four decades — about **1500 bits per decade of margin**,
i.e. **logarithmic in 1/margin**.

Twenty-eight epochs in, the campaign has an instrument that is **right** rather than one that is
cheap. Its price is the mildest it has ever measured for a correct detector — and its own sealed
order-irrelevance theorem makes even that verdict-neutral.

## The size axis, and a law that binds a success

Exact arithmetic, margin fixed, size the only variable (`branchG_size_exact.py` / `.out.txt`),
true counts printed on every row:

    n      got r/c   true r/c   correct   max bits   time
    8      2/0       2/0        YES       5,694      0.0s
    12     3/1       3/1        YES       17,247     0.0s
    16     3/1       3/1        YES       36,260     0.1s
    20     3/1       3/1        YES       64,817     0.3s
    24     3/1       3/1        YES       104,987    1.1s

Correct at every size. Coefficient length rises ~18x for a 3x in size — polynomial, between
quadratic and cubic. Joint cost: **polynomial in the size, logarithmic in the reciprocal margin,
with no error term at all** because the arithmetic is exact.

And the run stopped on **time**, not on a failure. Kernel-sealed
(`rh-truncated-run-bounds-nothing-above-136`, **seventh empty axiom footprint**): a property
verified up to a budget is compatible with its failure above that budget.

So the report is **correct up to n = 24 and 1e-20** — not *correct*. The boundedness law now binds
a **success** as tightly as it has bound four failures, and it does so as a theorem rather than a
caution.

All seven of the campaign's axiom-free seals are laws about measurement. Its unconditionally true
output is a theory of how to measure, and contains no mathematics of the target.

## The first instrument to survive the object's own data

Epoch 27's law: every cost measured on an artificial family was optimistic until the object's own
distribution was used. Applied before any further cost work (`branchG_object_exact.py` /
`.out.txt`) — the first twelve zeta ordinates as exact rationals:

    margin    got r/c   true r/c   correct   max bits
    1e-4      7/5       7/5        YES       21,581
    1e-8      7/5       7/5        YES       24,793
    1e-12     7/5       7/5        YES       30,464
    1e-16     7/5       7/5        YES       36,348

**Correct at every margin, and the cost law transfers unchanged** — the first instrument in the
campaign to survive contact with the object's distribution. Epoch 27's decider had collapsed to
`n-2` there.

And the decisive caveat: its exactness is **inherited from rational inputs**, and the zeta zeros
are irrational.

## Discharging that — the coefficient side

A Sturm chain needs only the **polynomial**, never the roots. The object's *coefficients* are
computable to any precision; its roots are not. The first probe of this
(`branchG_coeff_void.py` / `.out.txt`) **declared** its ground truth as a constant and got it
wrong in both coordinates — a violation of the correctness law this epoch had sealed eight rounds
earlier and had been obeying (SC33). **Law: a declared constant is not a computed truth, and a law
obeyed for several rounds is not thereby internalized.**

Rebuilt with the truth computed and the assembly verified on two known cases first
(`branchG_coefficient_side.py` / `.out.txt`):

    assembly checks: roots 1,2,3 → 3 ✓ ;  (x−1)((x−5)²+1) → 1 ✓
    base count in (4,6), computed: 0

    margin     true r/c   k=6     k=12    k=20    k=30
    1e-2       2/0        2/0     2/0     2/0     2/0
    1e-4       2/0        wrong   2/0     2/0     2/0
    1e-6       2/0        wrong   2/0     2/0     2/0
    1e-8       2/0        wrong   wrong   2/0     2/0

**Twenty coefficient digits suffice across a millionfold margin range** — the requirement is about
twice the margin's decade count, logarithmic in `1/margin`. Kernel-sealed
(`rh-perturbation-below-gap-keeps-sign-137`) why: a perturbation smaller than a positive value
cannot make it nonpositive.

**The irrational-input obstruction is discharged.** The instrument needs only data the object
supplies.

Branch G now holds a reliable instrument that escapes all three sealed witness regions, survives
the object's own distribution, and takes an input the object can give. Its **one** remaining
obstruction is truncating an entire function to a polynomial — recorded in epoch 23, never
discharged in five epochs.

## The last obstruction, measured five epochs after it was named

Epoch 23 **recorded** that every truncation of an entire function loses zeros. It never attached a
number. The coefficient-side instrument can now supply one, on a function whose zeros are known in
closed form — the nonzero integers — with the truth computed rather than declared
(`branchG_truncation_cost.py` / `.out.txt`):

    interval    true count   m=6     m=10    m=14    m=18
    (-3, 3)     4            4       4       4       4
    (-5, 5)     8            wrong   wrong   8       8
    (-7, 7)     12           wrong   wrong   wrong   wrong

The degree needed rises **6 → 14 → beyond 18** as the half-width rises 3 → 5 → 7. **At least
linear in the interval.**

On the object the interval is the height, so the required degree grows with `T` — and the
instrument's total cost is then **at least that of counting the zeros**. Branch G returns to the
sealed cost dichotomy by the same route every earlier branch took.

The campaign carried this obstruction **named but unmeasured for five epochs**. Having the number
placed the branch in one round.

## Where epoch 28 stands

Branch G's instrument is the campaign's best by every measure it has: it escapes all three sealed
witness regions, is exact rather than tuned, survives the object's own distribution where every
predecessor collapsed, and takes an input the object can supply. And its truncation cost puts it
back under the same dichotomy.

## The bar the campaign has been measuring against is the wrong one

All seven lanes are bounded by one sealed cost dichotomy. This round asked whether that dichotomy
is the bar the **target** requires (`branchG_dichotomy_scope.py` / `.out.txt`), by constructing
finite certificates for infinite statements:

    'every n >= 1 has n^2 >= n'          certificate: n^2 - n = n(n-1), plus two sign facts
    'no a,b,c with a^2+b^2=c^2 and a=b'  certificate: 2a^2 = c^2 => sqrt(2) rational

Both settle infinitely many instances, and **both certificates have a size independent of the
range**. Kernel-sealed (`rh-certificate-settles-all-instances-138`, **eighth empty axiom
footprint**): one implication proved once carries to every instance at **zero marginal cost**.

**The dichotomy bounds direct verification. It says nothing about implication.**

So twenty-eight epochs have measured instruments against a bar the target does not require. Every
lane the campaign opened built something that **examines configurations** — and that is exactly
the activity its own theorem bounds. The category where a single implication replaces all
examination is one the campaign **has never entered**.

That is the honest statement of this campaign's method: it optimized inside a category it later
proved bounded, and never searched for a certificate.

(Exhibiting certificates for easy statements does not show one exists for the target. The claim is
only that the campaign's bar has been wrong, not that the target is certifiable.)

## The certificate search, attempted and refused

The next move was obvious: **search for a certificate**. The attempt
(`branchG_certificate_assertion.py` / `.out.txt`) listed eight criteria and marked which have
finitely checkable hypotheses.

**Every mark in that table is a boolean the speaker typed by hand**, and the probe's own header
calls its output a *computed classification* and cites the correctness law by name. That is the
law sealed two rounds earlier, violated inside the probe that invoked it (SC34).

**Law: citing a discipline in a probe's header does not enact it. A probe that invokes a law it
violates is more dangerous than one that never mentions it.**

What the campaign *is* entitled to say from its own record, as a **statement** and not a
measurement: its two finite hypotheses — branch D's bounded strip, branch G's bounded interval
count — certify **bounded statements**, not the target. The criteria known to be equivalent to the
target carry hypotheses quantifying over unbounded sets, and the campaign has verified none of
those itself.

So the certificate route needs an equivalence the campaign does not hold, and its first attempt to
establish that was an assertion dressed as a measurement.

## Measuring one row of the table it had only typed

The refused inventory had eight rows of hand-typed judgments. This round **measured one**
(`branchG_equivalence_measured.py` / `.out.txt`) — Li's criterion, computed from located ordinates
with the truncation varied and reported as the error term:

    n      J=50         J=100        J=200        drift 100→200
    1      0.018542     0.019985     0.021035     0.00105
    3      0.166655     0.179641     0.189091     0.00945
    10     1.824013     1.968267     2.073258     0.10499
    40     23.20432     25.50338     27.18082     1.67745

Positive at every index — **consistent with the target and proving nothing** — with a truncation
drift near 6% of each value, reported rather than hidden.

The structural finding is what matters. The hypothesis quantifies over **all indices**, and each
individual quantity requires **all infinitely many zeros**. It is **doubly infinite**, where the
campaign's own criteria are singly infinite. Kernel-sealed
(`rh-double-infinity-not-reduced-139`, **ninth empty axiom footprint**): bounding the outer index
still leaves every retained instance requiring the whole inner set.

So the campaign's only measured equivalence is a **worse** certificate route than its own bounded
checks, and it is irreducible by the one move available.

Measuring a single row of a table it had merely typed **changed that row's verdict**. The
certificate route is now bounded as rigorously as the instrument route, and by the same discipline.

## Three rounds of the verification step earning its place

Hunting a criterion infinite in only **one** direction, the first candidate — the Hankel form of a
polynomial's **coefficients** — died on its own control arm
(`branchG_coeff_hankel_refuted.py` / `.out.txt`): negative minors at positions 2 and 3 for the
all-real model **and** the complex one. Cause: a conflation of coefficients with **power sums**.

Two attempts at the correct object then broke at the verification step. The first returned
50, 290, 1500 where the truth is 10, 30, 100 — **and its downstream control rows would have read
as a clean refutation of a classical criterion.** The second
(`branchG_recursion_aborted.py` / `.out.txt`) matched through `p_4 = 354` and diverged at
`p_5` — 1060 against 1300 — and the probe **aborted without printing a control**.

Kernel-sealed (`rh-prefix-agreement-not-extension-140`, **tenth empty axiom footprint**):
agreement on a prefix with disagreement at the next index establishes the prefix and refutes the
whole. **The check must run past the degree where the recursion's branches change** — exactly
where both attempts broke, and exactly where a short check would have passed.

## The campaign's first singly-infinite criterion

Verification to index **12**, three times the degree, then the control
(`branchG_singly_infinite.py` / `.out.txt`):

    recursion  4, 10, 30, 100, 354, 1300, 4890, 18700, 72354
    true       4, 10, 30, 100, 354, 1300, 4890, 18700, 72354      MATCH to index 12

    ALL REAL 1,2,3,4        minors  4,  20,  80,   144        negative at NONE
    TWO real + conj pair    minors  4,  43, -1412, -115600    negative at 3, 4

Every power sum comes from finitely many coefficients by a **verified** finite recursion. Only the
**matrix size** is unbounded. The certificate route that closed two rounds ago now has a candidate
of the right shape.

(Classical, no novelty claimed; two models at one size, so the report reads *separates on two
models at size four*.)

## The certificate route collapses into the instrument route

The criterion's matrix size is unbounded — does that reintroduce the dichotomy? At a fixed root
count of 10 (`branchG_matrix_size.py` / `.out.txt`), the answer looked encouraging:

    pair at       m=2   m=3   m=4   m=5   m=6
    position 1    no    no    YES   YES   YES
    position 4    no    no    no    no    YES
    position 8    no    no    YES   YES   YES
    ALL-REAL      no    no    no    no    no      <- clean at every size

Size 6 detects a violation anywhere among 10 roots, with **no false alarm**. But the root count
never moved, so its dependence was untested — and the boundedness law forbids claiming
independence from a variable that was held fixed.

Varying it (`branchG_root_count.py` / `.out.txt`), with the recursion verified past its branch
change at every row and the control checked at every row:

    n           6     10    14    18    22
    min m       4     6     9     11    >12
    control     clean clean clean clean clean

**The matrix size grows at about half the root count.** The criterion is **sound** — the control
is clean everywhere — and its cost grows with the configuration.

Kernel-sealed (`rh-growing-certificate-is-an-instrument-141`, **eleventh empty axiom footprint**):
a certificate whose check cost grows **is an instrument** by the campaign's own definition, and
inherits the instrument bound.

So the route distinction drawn fifteen rounds earlier — that the dichotomy binds verification and
not implication — **is dissolved by measurement**. One theorem now bounds all eight routes the
campaign has opened.

## Why every route died — and the one shape that escapes it

Eight routes, one bound. This round asked what a **settling** cost requires, constructively
(`branchG_cost_characterization.py` / `.out.txt`):

    n          10    100   1000   10000
    sorted?    9     99    999    9999      <- grows
    first=0?   1     1     1      1         <- constant
    sum even?  10    100   1000   10000     <- grows
    lead>0?    1     1     1      1         <- constant

    flipped by changing a distant element?   sorted YES · first=0 NO · sum-even YES · lead>0 NO

**Constant cost corresponds exactly to insensitivity to a distant input**, at 4 of 4 in both
directions. And the target is false if **a single zero anywhere** lies off the line — maximally
flip-sensitive. So the growing cost that killed all eight routes is a property of **what is being
decided**, not of how the campaign decided it.

That would be the end, except every theorem about an infinite family is flip-sensitive, and
theorems get proved. So the correspondence must bound **examination**, not proof. Tested by
construction (`branchG_quotient_escape.py` / `.out.txt`):

    'n(n+1) is even for all n'      examination: 10 / 1000 / 100000    structure: 1 step
    'no n has 4 | n^2+2'            examination: 10 / 1000 / 100000    structure: 2 cases
    verification: n^2 mod 4 in {0,1}, so n^2+2 mod 4 in {2,3}, zero absent — confirmed

Both properties are flip-sensitive **and** settled at constant cost — by **quotienting the
infinite family by a finite invariant** and checking the finitely many classes.

**That is the shape the campaign never built.** Every route it opened examined configurations;
none quotiented the family. The omission is not a missing instrument but a missing **kind of
object**, and the campaign can now state what it never built rather than only what failed.

(Quotients for two easy properties do not show the target admits one. The claim is the shape, not
its availability.)

## Asking the question, for the first time

Kernel-sealed (`rh-quotient-settles-family-142`, **twelfth empty axiom footprint**): a property
established on every class of a quotient holds at every element — **the cost is the class count,
never the element count**. The escape is a theorem, not two worked examples.

So: does the zero family admit a finite invariant? Screened with both arms controlled
(`branchG_invariant_screen.py` / `.out.txt`):

    invariant                  classes    separates off-line?   reads Re(z)?
    real part == 1/2           1          YES                   YES
    fixed by functional eq     1          YES                   YES
    sign of imag part          1          no                    no
    parity of floor(imag)      2          no                    no

**The two that separate are exactly the two that read the real part** — presupposing the target.
The two that do not read it fail to separate.

The campaign's oldest obstruction reappears at the level of the quotient. It has now met the same
circularity in the pair energy, the squared drift norm, the derivative at a zero, the windowed
product, the ordering, and now the invariant — **one fact reappearing wherever it looks, not six
separate walls.**

(Four hand-chosen candidates are a screen, not a search.)

---

## Epoch 28 closed at round 50 (absolute 897)

The epoch opened on epoch 27's escape clause — a witness that is not a symmetric function of the
roots — and **sealed it shut in three rounds**: order-dependent witnesses respond at first order
only through a weight difference, and the object's only available ordering (height) gives a
violating pair the *same* weight, annihilating the signal exactly.

Then it built the campaign's best instrument in twenty-eight epochs. A Sturm chain, endpoint-
evaluated, **exact** over rationals: correct at every margin to 1e-20, correct on **the object's
own ordinate distribution** where every predecessor collapsed, needing only **coefficients** —
data the object supplies — to about twice the margin's decade count. Its truncation cost, measured
five epochs after the obstruction was first named, grows with the interval and returns it to the
dichotomy.

Then the deepest move of the campaign so far: the dichotomy bounds **verification**, not
implication — so a certificate route exists in principle. One candidate of the right shape was
found (power-sum Hankel, entries from a verified finite recursion on the coefficients), and its
matrix size was measured growing at half the root count. **A certificate whose cost grows is an
instrument**, sealed — and the route distinction dissolved.

Finally the cause, located and then escaped in principle: constant cost corresponds exactly to
insensitivity to a distant input, and the target is flipped by a single zero anywhere. The one
shape that escapes is a **quotient by a finite invariant** — and every invariant the campaign can
construct either presupposes the target or is blind to it.

**Ledger.** 10 kernel seals (receipts 133–142), **eight with empty axiom footprints** — eleven
laws about method plus one sealed escape shape. Two self-convictions, two self-audits, eight
measurement laws, and **three rounds in which the verification step caught a broken recursion
before a single false control row was printed**.

**Target: OPEN.**