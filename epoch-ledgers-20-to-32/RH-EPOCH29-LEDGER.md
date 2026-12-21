# RH epoch 29 — searching for the invariant, and finding a discrete separator

Epoch 28 sealed the only escape from every bound the campaign has measured: a **quotient by a
finite invariant**, whose cost is the class count and never the element count. It then screened
four *coordinate* invariants and found every one either presupposes the target (reads `Re(z)`) or
is blind to it. Epoch 29 opens by searching **analytic** data instead — quantities determined by a
zero's position without being that position.

## The analytic screen reproduces the coordinate dichotomy

`branchH_analytic_screen.py` / `.out.txt`, both arms controlled:

    invariant                 finite-valued?   separates?
    local multiplicity        yes              no
    H''/H' at the zero        NO (continuous)  YES
    |H(1 - conj z)|           —                no   (VOID: see below)
    sign of arg H'(z)         yes              no

The separating candidate is **continuous** — it cannot quotient a family into finitely many
classes. The finite ones are blind. Same dichotomy, one level up.

(The reflection row is **void**: the model placed its off-line zeros symmetrically about the line,
so the functional equation held by construction and the invariant was blinded by the model, not by
the mathematics.)

## A discrete separator that reads no coordinate

The discharge condition was a quantity whose separating information is **discrete**. Counting
zeros inside a **reflection-closed disc** is one (`branchH_discrete_separator.py` / `.out.txt`),
with the pairing built as a consequence rather than placed by hand:

    displacement d    zeros there   counted    integer?   separates?
    0 (on the line)   2             1.0        yes        control
    0.001             4             2.0        yes        YES
    0.01              4             2.0        yes        YES
    0.1               4             2.0        yes        YES

**One on the line, two off it** — integer at every row, separating at a displacement of 1e-3, and
reading no coordinate. It is **not margin-blind**.

And the honest identification: this is the campaign's own **contour count** from branches D and E,
seen through the functional equation's pairing. The *discreteness* is genuinely new; the **cost is
one the campaign has already bounded**.

Kernel-sealed (`rh-reflection-count-gap-143`): the gap is **exactly one**, not two. So the seal
from epoch 27 — that a count difference is at least 2 — protects the *joined question*, not this
separator, and cannot be transported. **Law: a seal is re-derived on every new object it is
applied to; its hypotheses were measured on the object that produced it.**

A gap of one tolerates **no** miscount, and the campaign has never shown an instrument exact
enough for that on the object.

## The separator's cost, split and then bounded

The gap is one, so no miscount is tolerable. Two measurements
(`branchH_gap_and_cost.py` / `.out.txt`): **50 samples suffice at every displacement** from 0.1
down to 1e-4 — the cost does not grow as the violation shrinks — and the gap **widens with the
number of enclosed violations** (1, 2, 3 pairs → gap 1, 2, 3). Both caveated: the constant cost is
the epoch-25 **clearance** law, and the hardest case is a single violation where the gap stays 1.

Applied globally over a box (`branchH_global_cost.py` / `.out.txt`), the minimum sample count per
side is **25 at box heights 4, 8, 16 and 32** while the enclosed zeros rise 6 → 34. But the
per-sample work grew with the root count, because the model was defined *by its roots*.
Kernel-sealed (`rh-bounded-times-growing-grows-144`): a bounded factor times a growing one still
exceeds any budget. **The campaign sealed its own best news as insufficient in the round after
measuring it.**

That left one question: is the growing evaluation factor an artifact of the model? The first probe
(`branchH_void_probe.py` / `.out.txt`) is **void** — it grew the box along the imaginary axis while
the chosen function's zeros lie on the real one, so the enclosed count stayed at **2** in every
row. SC35, the one-variable law violated in a probe that cites it. **Law: the varied quantity is
printed in the table.**

Applied (`branchH_bounded_cost.py` / `.out.txt`), enclosed count printed:

    width W    ENCLOSED zeros   min NP   total evals
    4          4                25       100
    8          8                25       100
    16         16               25       100
    32         32               25       100
    64         64               25       100

**One hundred evaluations count sixty-four zeros correctly, and the cost does not move across a
sixteenfold growth.** For the first time in twenty-nine epochs the campaign has measured a
**bounded total cost** for a correct count of a growing family.

It holds where the evaluation is **analytic** (one call per sample, independent of the enclosed
count) and the contour's **clearance is constant**. The object's zeros crowd, so its clearance
shrinks — the epoch-25 law, unrepealed, and now the single named wall.

## Crowding resistance, and the object's geometry

The single wall was the epoch-25 clearance law. The first crowding probe
(`branchH_crowding_confound.py` / `.out.txt`) **named its own confound in its output**: it scaled
the box with the spacing, so it measured scale invariance — already known — not crowding.

Done right, box **fixed** while the spacing halves (`branchH_crowding_fixed_box.py` / `.out.txt`):

    spacing s   ENCLOSED zeros   min NP   total evals
    1           8                25       100
    0.5         16               25       100
    0.25        32               25       100
    0.125       64               25       100
    0.0625      128              25       100

**One hundred evaluations count one hundred twenty-eight crowded zeros in a box that never moves.**
The separator is **crowding-resistant** — and the reason is exact: the contour keeps a fixed
distance from the line the zeros crowd along, so the clearance never shrinks even as the spacing
does. The epoch-25 law is respected, not violated; the campaign had been measuring clearance in a
geometry where it collapsed.

Does the **object's** geometry have that form? On the real ordinates
(`branchH_object_geometry.py` / `.out.txt`), a reflection-closed box spanning ordinates 10–20:

    VERTICAL side   Re = 1/2 - 0.3, parallel to the line   max |zeta'/zeta| = 4.85   clearance 0.3 (FIXED)
    HORIZONTAL side Im = const, crossing the line          max |zeta'/zeta| = 1.77   clearance 0.884
    local zero spacing there: 3.196

**The vertical side dominates by a factor of nearly three** — and its clearance is fixed by
construction. So at the tested height the object's geometry **is** the favourable one, with the
crowding perpendicular to the binding clearance.

The boundary is named: the horizontal clearance is half the local spacing, which shrinks like
`1/log T`, so the unfavourable regime arrives only **logarithmically slowly**. The crossover height
is unlocated.

## The cost law on the object

No crossover appears (`branchH_crossover_hunt.py` / `.out.txt`) — the vertical side binds at every
tested height with the ratio settling near 2:

    first index   gamma    vertical   horizontal
    10            49.8     4.84       1.35
    100           236.5    5.70       3.25
    400           679.7    6.57       3.13

The favourable geometry persists across a fourteenfold height range. But **both roughnesses grow**,
so the model's flat cost does not transfer unchanged. Characterizing that growth
(`branchH_growth_law.py` / `.out.txt`), with **both** normalizations printed before either was
read:

    j     gamma     rough    rough/log(g)   rough/g^0.25
    10    49.8      4.85     1.241          1.826
    100   236.5     5.75     1.053          1.467
    400   679.7     6.56     1.006          1.285
    800   1183.7    7.35     1.038          1.253

**The logarithmic normalization settles at 1.0**; the power normalization falls by a third and
settles nowhere. The separator's cost on the object grows like **log T**, the mildest law the
campaign has measured *on the object* in twenty-nine epochs.

And its own epoch-26 seal (`rh-order-irrelevant-to-dichotomy-121`) makes a logarithmic cost
**verdict-neutral**. The best instrument this campaign has ever built — reading no coordinate,
crowding-resistant, matching the object's geometry, costing `log T` — is bounded by the earliest
general theorem it proved.

## What the logarithmic law actually buys

Kernel-sealed (`rh-log-cost-still-unbounded-146`): a logarithmic cost exceeds any budget `B` once
the height passes `exp(B/c)`. With the campaign's own measured `c ≈ 1.0`
(`branchH_reach.py` / `.out.txt`):

    budget (samples/side)   reach in height        zeros below it
    10                      2.2e+4                 2.5e+4
    25                      7.2e+10                2.5e+11
    100                     2.7e+43                4.2e+44
    200                     7.2e+86                2.3e+88
    700                     1.0e+304               1.1e+306

**One hundred samples per side reaches height 1e43** — about `1e44` zeros. A logarithmic cost makes
the reach **exponential in the budget**.

And it settles the target **nowhere**. The campaign's own epoch-25 seal
(`rh-finite-verification-never-proves-112`) says verification never extends past its region; an
astronomically large verification is still a verification.

So the campaign's two oldest general theorems now bite the same instrument from opposite sides:
the **cost dichotomy** says the cost is unbounded, and the **verification wall** says that even an
unbounded reach would not settle the target. Its best instrument is bounded twice over by
theorems it proved itself.

(The constant was measured over a 24-fold range at low heights; these figures extrapolate it forty
orders of magnitude with no evidence at that scale, and omit the precision cost entirely. They are
a consequence of the measured law, not a demonstrated reach.)

## The circularity, closed by an equation — then escaped

The last candidate for an invariant outside the seals was the **functional equation's pairing**
`z -> 1 - conj(z)`, whose fixed points are exactly the critical line and which appeared to be
defined without coordinates. It is not (`branchH_pairing_identity.py` / `.out.txt`):

    z == 1 - conj(z)   <=>   z + conj(z) == 1   <=>   2 Re(z) == 1

    verified: |z - pair(z)| = 0.02 and |2Re(z) - 1| = 0.02 — equal to 20 digits

**The fixed-point test is algebraically identical to reading the real part.** The circularity that
had appeared in six representations is now an *equation* in its seventh.

And the escape is the quantity the epoch already had. The **reflection-closed count** is a property
of the zero **set**, not a function of any point (`branchH_set_property.py` / `.out.txt`):

    Re of the enclosed pair    0.52    0.58    0.70      count  2.0  2.0  2.0   <- blind to where
    one on-line zero                                     count  1.0
    plus one off-line pair, no existing Re changed       count  3.0   <- sensitive to whether

Kernel-sealed (`rh-set-property-invariant-147`, **thirteenth empty axiom footprint**): a function
of a set is unchanged by any map preserving that set, so it **cannot equal a coordinate of any
element**. The campaign's escape from its own seven-times-repeated circularity is a theorem, and
it is the first of its thirteen axiom-free seals to state something **positive** rather than a
discipline.

## Where that leaves the campaign

Three sealed walls: the **circularity**, the **cost dichotomy**, the **verification wall**. Exactly
one object — the reflection-closed count — clears the first. It costs `log T` and its verdict is a
verification, so the other two still bind it.

## Scoping the verification wall — and the exit's requirement, located in the object

The epoch-25 wall says a property verified on a region never extends past it, because a separating
predicate always exists. That predicate is **arbitrary** by construction. Among **invariant**
properties it cannot exist (`branchH_wall_scope.py` / `.out.txt`):

    invariant property, action n -> n+4:   4 representatives settle ALL integers   (agree on every orbit)
    non-invariant control:                 disagrees within its own orbit          (as required)

So a bounded verification settles an unbounded set **precisely when the property is invariant
under an action with finitely many orbits** — which is epoch 28's quotient escape, seen from the
other side. The campaign says that plainly rather than presenting it as new. Two of its three
walls therefore share **one** exit; the circularity needed a different one, already cleared.

The exit's requirement is now testable on the object (`branchH_action_screen.py` / `.out.txt`):

    action                  preserves the zero set?   max orbit size   #orbits on 16 zeros
    functional involution   YES                       1                16
    complex conjugation     YES                       2                8
    shift by a gap          no                        9                15
    scale the height        no                        9                16

**Preservation and large orbits are in strict tension.** The object's set-preserving symmetries are
**involutions** — orbits of size at most 2, hence infinitely many orbits on the full set. The two
actions with larger orbits do not preserve the set at all.

That moves the campaign's obstruction from a property of its instruments to a **symmetry property
of zeta**: the exit needs the zero set to carry an action it appears not to have. For the first
time in twenty-nine epochs the wall is stated as a fact about the object rather than about a
method.

(Four hand-chosen actions are a screen, not a search.)

## The exit's action, sealed out and then screened absent

Kernel-sealed (`rh-involution-many-orbits-148`): a set of size `n` covered by orbits of size at
most `k` needs at least `n/k` orbits. So an **involution** on an infinite set gives **infinitely
many orbits** — the object's two set-preserving symmetries provably cannot supply the exit.

That leaves an action of order above two. Screened on the object's own zeros, with the identity
run first as a control (`branchH_larger_actions.py` / `.out.txt`):

    candidate                      images landing in the set
    identity (CONTROL)             12 of 12   <- the test works
    z -> z + 2*pi*i/log 2          0 of 12
    z -> z + i*gamma_1             0 of 12
    z -> 2z - 1/2                  0 of 12
    z -> z + i*(gamma_2-gamma_1)   1 of 12

**No translation or dilation preserves the zero set.** That is the classical fact that the
ordinates are not in arithmetic progression — the campaign claims no discovery, only that its own
exit's requirement fails against it.

## Where twenty-nine epochs land

The campaign's obstruction has moved, over twenty-nine epochs, from "our instruments are too
weak" to a **named requirement on zeta's zero-set symmetry**:

> the exit that lifts two of the three walls needs a set-preserving action with unbounded orbits;
> the zero set's symmetry appears exhausted by two involutions, whose orbits are sealed too small.

That is the sharpest statement about the **object** this campaign has produced, and it rests on a
screen of four actions plus a classical fact, not on a proof.

## The escape closed at its widest formulation

The quotient escape does not actually need a **group action** — only a map onto finitely many
classes on which the property is decidable. A finite **partition** is the general form. Screened
with both arms present in every class count (`branchH_partition_screen.py` / `.out.txt`):

    partition                classes   mixed classes   pure?   reads Re(z)?
    height band mod 4        4         1               no      no
    parity of floor(Im)      2         1               no      no
    height / gap mod 3       3         1               no      no
    distance to the line     2         0               YES     YES

Every height-based partition has a **mixed class**; the only **pure** one reads the real part and
presupposes the target.

The reason is the campaign's own elementary finding from epoch 28: **a violating pair shares its
height with the on-line zeros.** Nothing built from the height can separate them, so the escape
fails without needing a group action at all.

That single observation — a pair at `1/2 ± d + i*gamma` has the *same gamma* — has now closed
**branch F** (the order-dependent witness, epoch 28) and **the general quotient escape** (here).
The campaign's two most sophisticated routes are bounded by its simplest fact.

## The escape sealed, and a third screen with the same verdict

Kernel-sealed (`rh-shared-coordinate-no-partition-149`, **fourteenth empty axiom footprint**): any
classification built on a coordinate two points **share** assigns them the same class. So **no**
height-based partition can separate a violating pair from the on-line zeros it shares that height
with — the widest escape is closed by a **theorem** where four screened examples had stood.

That leaves a coordinate the campaign has never exhibited. Screened
(`branchH_third_coordinate.py` / `.out.txt`), both arms:

    candidate            on-line          off-line              separates?
    multiplicity         1                1                     no
    orientation of Z     1                1                     no
    |chi| at the zero    1.0 (exactly)    0.991927, 1.00814     YES

The separating candidate is the classical fact that the functional equation's factor has magnitude
**exactly one on the critical line**. It separates **by reading the real part** in analytic
clothing, and it is **continuous**. It fails both requirements at once. (The two off-line values
multiply to within 1e-4 of 1 — the functional equation's own symmetry showing up in the
measurement.)

**Three independent screens — coordinate, analytic, third-coordinate — return one dichotomy:** the
separating quantity is continuous, the finite quantities are blind. Two epochs have produced no
finite separating quantity.

## The separator has no margin blindness at all

Is the campaign's dichotomy — separating quantities are continuous, finite ones are blind — a
theorem? Two finite-valued discontinuous quantities were built to refute it
(`branchH_dichotomy_scope.py` / `.out.txt`), and **both report "on the line" for a pair displaced
by 1e-12**, because the tolerance is written into their definitions. Margin blindness placed in
the definition is not a refutation. The dichotomy governs quantities computed from a **single
point**; the campaign's set-property count escapes it, as sealed thirteen rounds earlier.

Pushed to its limit, contour and sample count both fixed, truth printed
(`branchH_count_limit.py` / `.out.txt`):

    d        1e-3  1e-6  1e-9  1e-12  1e-15  1e-18  1e-25  1e-35
    true     2     2     2     2      2      2      2      2
    counted  2.0   2.0   2.0   2.0    2.0    2.0    2.0    2.0     correct at all eight

**No failure across thirty-two orders of magnitude.** Kernel-sealed why
(`rh-cardinality-jump-150b`): two distinct counts differ by **at least one whole unit**, so the
signal cannot shrink with the geometry that produced it.

Margin blindness defeated **five** of this campaign's instruments across six epochs, and epoch 28
proved it structural for every *symmetric witness*. The reflection count shows none — because it
is not a symmetric witness but a **set property**.

## The separator, fully characterized

Reads no coordinate · is a set property (sealed) · signal cannot shrink (sealed) ·
crowding-resistant · matches the object's geometry · costs `log T` · reaches height `1e43` at 100
samples.

And still bound by the **cost dichotomy** and the **verification wall**. The campaign holds
nothing past either.

## The separator is additive — and a reading retracted in the same round

Measured (`branchH_additivity.py` / `.out.txt`), three stacked regions of one set holding an
off-line quadruple:

    lower  = 3.0000001
    upper  = 4.0000006
    sum    = 7.0000007      union = 7.0000017      agree to 1 part in 1e6

The separator **decomposes**: a verdict on a tall region is the sum of verdicts on its parts.
None of this campaign's earlier instruments had that.

**Retracted in the same round (SC36 / RR63):** the probe printed a reading claiming this forces
the verification wall's separating predicate to be a linear functional. It does not follow — the
wall quantifies over predicates on *sets*, and additivity is a property of **our** instrument, not
a constraint on the wall's adversary. The measurement stands; the reading is gone.

**Law written:** a probe aimed at a sealed obstruction states what it measured about our
instrument, never what that forces on the obstruction's adversary.

## Additivity buys nothing — decomposition multiplies the price

The hope was that additivity lets a tall region be covered cheaply in pieces. Measured
(`branchH_cost_of_decomposition.py` / `.out.txt`), one region of height 20 holding 40 zeros:

    pieces    1     2     4     10    20
    samples   40    80    160   400   800     rises exactly linearly

Each piece pays the same floor the whole region paid. **Kernel-sealed**
(`rh-decomposition-multiplies-cost-151`, trust base **one axiom** — this campaign's weakest):
under a constant positive per-piece floor, M pieces cost at least what the undivided region cost.

The theorem names its own escape: a floor that *falls* with the region. Measured directly
(`branchH_sample_floor.py` / `.out.txt`), ladder from a single sample:

    height        1   2   4   8   16   32
    true count    1   2   4   8   16   32
    min samples   2   2   2   2   2    2      flat across five doublings

The escape is closed. Decomposition is strictly wasteful, and the cost dichotomy is sealed on its
measured side.

The same table says something nobody asked for: **the price did not rise with the number of zeros
enclosed** — 32 zeros cost what 1 zero cost. On this instance the separator's price is set by the
contour's distance from the set, not by the set's size. Caveat carried: every zero sits exactly on
the line at integer height with the contour a full 1.5 away, the most favorable geometry the
object offers; the crowded and displaced measurements of earlier rounds are the counterweight.

## The instrument is blind to the one adversary that matters — and that is a theorem

The wall was attacked by trying to build two sets agreeing below a verified height, differing
above it. The first attempt (`branchH_wall_attack.py` / `.out.txt`) **failed on its own table**:
the global counts read 28 against 32, because a reflection-closed excursion turns a pair into a
quadruple and *adds two zeros*. The probe's printed reading claimed agreement one line under a row
that refuted it — the third time this campaign has done that. **Law written:** a probe building
two objects to be indistinguishable prints the discriminating quantity and checks it before
printing any reading.

The failure was the finding: a violation hidden from a counting formula must be **count
preserving**. Built that way (`branchH_count_preserving.py` / `.out.txt`), one quadruple replacing
two on-line pairs, discriminators checked first:

    region     all-on-line     with off-line quadruple
    below T    10.000002       10.000002      agree
    above T    3.9999994       3.9999994      agree
    GLOBAL     28.00002        28.00002       agree

**All three agree.** The separator cannot see it — not below the verified height, and not above
it either.

**Kernel-sealed** (`rh-cardinality-blind-to-swap-152`): any quantity depending on a finite set
only through its size assigns the same value to two sets of equal size. So the blindness is not a
resolution accident to be fixed with a finer box — it is a **theorem about the shape of the
instrument**. Every finer region whose count the violation preserves is closed with it.

**SC37, this epoch's own conviction:** forty-six rounds were spent characterizing this instrument
before it was ever tested against a configuration built to defeat it, and the first such test made
it blind. **Law:** an instrument is tested against a constructed adversary *before* any round is
spent characterizing it.

Every strength measured this epoch — reads no coordinate, additive, no margin blindness across 32
orders, price independent of the number of zeros — and this fatal weakness **have the same cause**:
it is a count.

**Surviving obligation:** a region whose count a violation *cannot* preserve. The campaign has not
exhibited one.

**Target: OPEN.**

---

## EPOCH 29 CLOSED — 50 rounds, absolute 898-947

**What was built.** A discrete, reflection-closed separator that reads no coordinate of any zero.
Measured across nine rounds: crowding-resistant (100 evaluations count 128 crowded zeros in a
fixed box), matches the object's geometry, costs `log T`, reaches height `1e43` at 100 samples a
side, additive over stacked regions, no margin blindness across **32 orders** of displacement, and
a price independent of how many zeros the region holds.

**What was sealed** (cable receipts 143-152; three with EMPTY axiom footprints, one at a single
axiom):

| seal | statement |
|---|---|
| `...invariant-147` | the reflection count is a set property, not a coordinate |
| `...no-partition-149` | a classification on a shared coordinate assigns the same class |
| `...cardinality-jump-150b` | two distinct counts differ by at least one whole unit |
| `...multiplies-cost-151` | under a constant floor, M pieces cost at least the whole |
| `...blind-to-swap-152` | a size-only quantity cannot separate two sets of equal size |

**What it cost.** The quotient escape was closed in four successive formulations — group action,
larger action, general finite partition, third coordinate — the last two by theorem and screen.
Three independent screens returned one dichotomy: separating quantities are continuous, finite
ones are blind.

**How it ended.** The first test against an adversary *constructed to defeat the instrument* made
it blind, and the kernel proved the blindness structural. The epoch's every measured strength and
its fatal weakness have the same cause: it is a count.

**Self-convictions (3) and self-audits (1), all discharged, six laws written:** price a probe with
the measured model · a detector's summation domain is fixed independently of the property detected
· a probe names its variable and proves it moved · compute the truth from the construction ·
a probe aimed at a sealed obstruction states what it measured, never what that forces on the
obstruction's adversary · print and check the discriminating quantity before printing any reading ·
**test an instrument against a constructed adversary before spending a round characterizing it.**

**Nine lanes, eight bounded by a stated reason:** C refuted · B at its floor · D ceiling-sealed ·
A+E closed by a proved information statement · F closed by an identity · G bounded by truncation
cost · H bounded by a theorem. Only the surviving obligation remains open: **a region whose count a
violation cannot preserve.** None exhibited.

**Target: OPEN.** No fact about the zeta function was added beyond classical statements the epoch
re-measured. The honest product of 50 rounds is one instrument, five kernel seals, six laws, and a
proved bound on how far counting can reach.
