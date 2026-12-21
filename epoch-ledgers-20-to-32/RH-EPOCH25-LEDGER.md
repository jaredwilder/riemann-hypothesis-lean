# RH epoch 25 ledger — branch D, the position count

Rounds 1-11 (absolute MSL rounds 698-708). Opened on the one need epoch 24 ended with: a
criterion whose object carries a **positive margin** rather than vanishing almost everywhere.

## The axis the campaign had never varied

Every criterion in epochs 22-24 asks *whether* a zero is at a place, so it is silent where there
is none — hence infimum zero, hence the margin obstruction at every level. A criterion asking
*where* a zero is would be nonzero everywhere. That is the presence-vs-position axis.

## The position count

By the argument principle, `N(sigma,T)` = the number of zeros with `Re rho > sigma` below height
`T` is computable from zeta on a contour **with no zero located**. It is an **integer**, so the
margin law does not touch it — kernel-sealed (`rh-integer-escapes-margin-102`): a real within a
tolerance below 1/2 of two integers forces them equal.

Two instrument defects, found and fixed:
- **zeta's own pole at s=1** sat inside the contour. Moving the bottom edge above it restored a
  control that had produced nothing usable.
- **long oscillatory edges**. Segmenting them drove the control error from 1.359 to **2.755e-04**
  against a requirement of 1/2 — four orders, and the decisive lever was structure, not precision.

Controls then reproduce known counts to **3e-15** and **4.4e-8**.

## What was verified, and what was refused

Verified: **no zero lies to the right of sigma = 0.51 up to T = 30**, decided as an integer with
no zero located (`branchD_position_count.py` / `.out.txt`).

Refused: the reading at `sigma = 0.501`, whose nearest integer is **ONE** — which would assert a
zero off the line. Its distance to that integer was 0.4258 where every validated row sat at
0.0132 or better, and no control existed that close to the line. Recorded, not omitted.

## The half-integer, and why the refusals were right for a better reason

A short contour (`branchD_short_contour.py`) shows the readings converging to **1/2**, not
degrading randomly. That is not error: **a zero lying on the contour contributes half its
residue**. So as `sigma -> 1/2+`, the count tends to `R + L/2` — R zeros strictly right, L on the
line. The integer escape fails exactly at the line.

Which turns the obstruction into a **test** (`branchD_half_integer_test.py` / `.out.txt`). The
total count `N = 2R + L` is an exact integer from the argument principle at `sigma < 1/2`. So
`R = N - 2A`, and RH says `A = N/2`. At T = 16, where N = 1:

    sigma        A                A - N/2
    0.51         0.01484852658    -4.851515e-01
    0.501        0.3837865591     -1.162134e-01
    0.5001       0.4881378576     -1.186214e-02
    0.50001      0.4988135384     -1.186462e-03
    0.500001     0.4998813536     -1.186464e-04

**One order per decade, converging cleanly to zero.** R = 0: no zero off the line below T = 16,
read off a convergent limit rather than a degrading estimate.

The earlier refusals stand; their ground changes from *accuracy* to *structure*.

## The extraction: two claims made, both tested, one retracted, one confirmed

The deviation is **exactly linear** in the distance to the line — `E/d` constant to seven digits
across five decades at -118.646 (`branchD_linearity.py`). A closed form derived for that constant
predicted 0.146 and was **refuted** by three orders and a sign; the constant is measured and
unexplained.

Linearity means one Richardson step recovers the limit exactly (kernel-sealed,
`rh-richardson-exact-105`). Two claims followed, and both were tested:

- **Claimed:** the approach to the line is circumvented — extrapolate from *safe* abscissae.
  **Refuted** (RR51): the count is flat away from the line, so extrapolating from 0.6 and 0.55
  returns the *total* count (0.99999996, 3.0000002) instead of zero.
- **Then claimed:** therefore the linear regime coincides with the region the instrument cannot
  compute. **Also refuted** (RR52), one round later, by testing it.

Inside the regime the extraction works (`branchD_extraction.py` / `.out.txt`), converging
**quadratically**:

    d       A_ext            R = 1 - 2*A_ext
    1e-3    0.4981875954     3.6248093e-3
    1e-4    0.4999981263     3.7474419e-6
    1e-5    0.4999999981     3.7487046e-9
    1e-6    0.5              3.7487172e-12

And at heights where several zeros contribute (`branchD_heights.py` / `.out.txt`):

    T     N    A_ext            R                time
    16    1    0.499999998126   3.748704591e-9   25.4s
    30    3    1.49999986315    2.73706085e-7    65.2s

**No zero of the object lies off the critical line below T = 30** — an integer position count
from a contour computation, with no zero located and no tabulated ordinate used anywhere. Cost
grows roughly as T^2, so the reach is bound by compute, not accuracy.

A failed test refutes the thing tested, not the general capability; an obstruction inferred from
one failure must itself be tested before it is filed. The campaign corrected itself twice in two
rounds on exactly that.

## RETRACTION: the half-integer construction was one instrument's error profile

Rounds 10-17 built a structure on the observation that the count approaches **1/2** as the
abscissa descends to the critical line: a convergent test, a linearity measured to seven digits,
a coefficient derived and refuted, a sealed Richardson extraction, runs at several heights, and
a verified statement that no zero lies off the line below T=30.

**All of it rested on the quadrature's error profile.** A second method exposed it:

- The vertical edges are the change in `log zeta` along them — accumulable from samples of zeta
  itself, needing no derivative and passing no poles. Adjudicated against a known count at a safe
  abscissa (`branchD_method_adjudication.py` / `.out.txt`): quadrature error **4.4e-8**,
  accumulation error **3.6e-25**. Seventeen orders, and 100x faster.
- The accumulation needs its sample spacing finer than the distance to the line, or it misses the
  phase swing entirely — sealed (`rh-undersampled-phase-107`). With the rule enforced at 4 samples
  per distance, the control returns **exactly 1** (`branchD_spacing_rule.py` / `.out.txt`).
- Run in the supposed informative regime (`branchD_direct_criterion.py` / `.out.txt`), 60,000 and
  120,000 samples at d = 1e-3 and 5e-4: the count reads **1.4e-16** and **6.0e-15**.

**Zero, not a half.** Which is correct: a zero sitting *on* the line lies strictly inside the
excluded region and is simply not counted. `A(sigma) = 0` for every `sigma > 1/2` — a step
function, not a limit approaching 1/2.

So RR53 retracted the verified statement, and RR54 retracts the entire half-integer construction
that produced it. What replaces it is simpler and better: the accumulation **directly certifies
no zero to the right of 1/2 + 5e-4 below T = 16**, with no extrapolation and no limit.

**Standing law (K688):** a structure discovered in the residuals of ONE instrument must be
reproduced on a SECOND before anything is built on it. Five rounds were spent on a structure that
a single validated run dissolved.

## What branch D actually produces, and its exact limit

With the method validated and the cost measured — **0.1372 ms per zeta evaluation**, certified
distance `d = 4T/NP` — the branch certifies (`branchD_reach.py` / `.out.txt`):

**No zero lies to the right of `1/2 + 0.000366` below T = 16**, count `-1.03e-14`, in 77 s.

The cost model is exact, so the limit is arithmetic rather than mystery. Kernel-sealed
(`rh-reach-never-zero-108`): a distance inversely proportional to a finite sample count is
**strictly positive**. The branch certifies an ever-thinner strip beside the critical line and
never the line itself, at any finite cost.

And the strip is a **zero-free region** — the same species the literature produces
(`branchD_strip_scaling.py` / `.out.txt`):

    budget    T=16       T=100      T=1000     T=10000
    1 min     2.93e-04   1.83e-03   1.83e-02   1.83e-01
    10 min    2.93e-05   1.83e-04   1.83e-03   1.83e-02
    100 min   2.93e-06   1.83e-05   1.83e-04   1.83e-03

It narrows with budget and **widens with height**, where a useful zero-free region narrows. Each
tenfold budget buys a tenfold crossover height and nothing more. (The comparison constant is
illustrative — the estate holds no citation for the literature's actual values, and that is
stated rather than papered over.)

So branch D reproduces a known species of result with worse scaling. That is its honest place.

## Four lanes, four forms of one fact

- **C**: the criterion admitted objects the target is false for.
- **A**: the sufficient quantity could not be computed on the object without destroying the
  property being tested.
- **B**: the instrument is blind exactly in the marginal regime.
- **D**: the certification is a strip that never closes on the line.

Four measured forms of one fact — the campaign's computations approach the target's difficulty
and do not arrive at it. Four forms are not a proof that no computation can arrive.

## The invariant, and breaking it

The certified width times the sample count is **4T** — in the original spacing design and in a
redesign that ties the spacing to the local zero spacing alike (`branchD_invariant.py`). So the
budget buys a fixed product, and the height-dependence is a reparametrization, not a capability.
Any real gain must come from a cheaper instrument.

It does. The phase swings fast only where zeta is small, and that is a **few percent** of the
height (`branchD_rapid_regions.py`): 5.6% below a tenth of the max, 0.57% below a hundredth.
Kernel-sealed (`rh-two-pass-cost-109`): a two-pass cost beats uniform exactly when the refined
fraction is below one and the coarse pass is cheaper — both met with wide margins.

The safe local criterion is `|zeta| < K |zeta'| h` — checkable without knowing the zeros. Tested
against a uniform reference (`branchD_adaptive_threshold.py` / `.out.txt`):

    uniform reference   150,000 samples   darg = -0.4003800639    34.7 s
    coarse pass           1,500 samples   flagged fraction 0.0080  2.0 s
    adaptive              2,086 samples   darg = -0.4003800639     0.5 s   diff 1.25e-14

**Identical to 14 digits at 1/72 of the cost.** The invariant is broken.

That came one round after SC30, where a probe was written whose first step cost 160 s against a
per-evaluation rate the campaign had measured two rounds earlier. **Law: once a cost model is
measured, every run is priced with it before it is written.** Applying it turned a wasted round
into this one.

## Branch E: escaping the strip by changing the shape

The ceiling is sealed against every speedup (`rh-speedup-preserves-ceiling-110`): for any positive
height, speedup factor and sample count, `4T/(gN) > 0`. So the 72x gain improved the **constant**,
never the ceiling. A sampling instrument certifies a strip forever.

The escape is an instrument whose output is an **integer**, not a distance. Count sign changes of
Z(t) on the line, compare with the analytic total (`branchE_integer_instrument.py` / `.out.txt`):

    T      sign changes   N(T) analytic   rounded   exact match
    25     2              1.946893386     2         yes
    50     10             9.948651657     10        yes
    100    29             29.01439588     29        yes

Equality means every zero below T is **exactly** on the line — no distance in the statement at all.

Then the campaign attacked its own instrument. First probe: scan the known close pair near 7005 at
steps spanning 400x — all reported 2, killing its own prediction. Its text had **assumed** the
separation was ~4e-4. **Law: a probe testing whether a resolution misses a feature must measure the
feature's scale first.** Measured (`branchE_separation.py` / `.out.txt`): the roots are
7005.0628661749205814 and 7005.1005646726467216, separation **0.03769849773** — a hundred times
larger than assumed, which is exactly why the 0.02 step resolved them.

Constructed against the measured value, the miss is real:

    step / separation    sign changes
    5                    0    <-- MISSED BOTH
    2, 1, 0.5, 0.2       2

So the integer count is a **lower bound**. Its equality with the analytic total certifies only when
the step is known finer than every local separation below T — a bound this campaign does not hold,
and precisely what Turing's method supplies. Branch E escapes the strip ceiling and certifies
nothing rigorously yet.

## Branch E assembled, and what it is worth

Kernel-sealed (`rh-count-completeness-111`): if the count is at most the zeros on the line, the
zeros on the line at most the analytic total, and the count **equals** that total, then all three
are equal. So the lane's whole rigor is two inequalities.

**The first holds by construction.** A sign-change scan can only miss roots, never invent them -
every counted flip of a continuous function is a genuine root. The measured miss (above) is
undercounting, which is the direction the squeeze tolerates.

**The second needed the total to an integer, not to many digits.** Margin to the nearest rounding
boundary, uniform grid T=20..200 (`branchE_total_margin.py`): never below **0.40**, where 0.5 is
the maximum possible.

Then the campaign refused its own comfortable number: N(T) jumps by 1 at every zero, so it crosses
every boundary between consecutive zeros, and a uniform grid cannot see that. Measured properly
(`branchE_zero_relative_margin.py`) the refusal was **wrong**:

    at midpoints between consecutive zeros, frac(N) = 0.980, 0.986, 0.010, 0.998, 0.971, 0.042, 0.962, 0.013

Near an **integer** every time, not sweeping uniformly - the unit jump and the elementary term's
growth track each other. Worst margin even 1% past a zero: 0.41154. The margin is real.

**The accumulation error is bounded, not assumed** (`branchE_error_bound.py`): the largest
per-step phase change on the horizontal path is at worst **3% of the wrapping threshold** (a factor
of 32 of safety), and S(T) is unchanged when the sample count quadruples.

So every named piece of branch E is answered - and every answer is **a measurement at sampled
heights, not a theorem over all of them**. That is the same wall branch B hit from the other side:
this lane verifies, it does not prove.

## The wall is a theorem

Both surviving lanes reached the same place from opposite sides: a computation over sampled
heights verifies and does not prove. That is not a shortfall of effort. Kernel-sealed
(`rh-finite-verification-never-proves-112`, **axiom footprint `{propext}` alone** - the campaign's
smallest):

> for any universe, any verified region S, and any point x outside it, there **exists** a property
> holding everywhere in S and failing at x.

So branch B's verification to T=200, branch D's strip below T=30, and branch E's integer count to
T=100 each reach exactly as far as they reach, and no accumulation of them approaches the target.
Extension requires an ingredient that is not a computation. The seal does not say what it is.

**Twenty-one kernel seals across four epochs. Every one a fact about the limits of the campaign's
own instruments. Zero facts about the zeta function.** That is the honest statement of what 746
rounds have formally established.

## Target

**OPEN.** This verifies what the literature verified past 10^13, and the instrument's reach is
bounded by the same approach-to-the-line the whole campaign has met at every level.

---

## Epoch 25 closed at round 50 (absolute 747)

Two lanes opened. Branch D put an integer position count against the presence/margin axis, had
its instrument adjudicated across 17 orders of magnitude, proved its own width-times-cost
tradeoff **invariant** under every spacing rule, then broke that invariant **72-fold** with an
adaptive threshold needing no knowledge of the zeros - and immediately sealed that the break
moves the constant and never the ceiling. Branch E escaped the ceiling by changing the
statement's *shape*, from a distance to an integer, and assembled a squeeze whose every piece is
answered.

The epoch's self-corrections are the record worth keeping:

- **SC30** - a probe priced at 160 s against a rate measured two rounds earlier. The law that
  followed (price every run with the measured model before writing it) produced the 72x break the
  very next round.
- **SA10 / C9** - a probe built on an *assumed* zero separation of ~4e-4 found both zeros at every
  step across 400x and proved nothing. Measured: **0.0377**, a hundred times larger. Then the miss
  was constructed against the measured value and is real.
- **K720 refused, DR34 reversed it** - the campaign called its own comfortable rounding margin a
  sampling artifact, measured properly at zero-relative heights, and found the refusal wrong.

**Ledger: 21 kernel seals across four epochs. Twenty-one facts about the limits of the campaign's
own instruments. Zero facts about the zeta function.** The wall both surviving lanes reached is
itself sealed: verification never extends past its region.

**Target: OPEN.**
