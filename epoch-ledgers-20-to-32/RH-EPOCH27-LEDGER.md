# RH epoch 27 — testing past the range, and an exact cost law

Epoch 26 closed on one sentence: its instrument was bounded *across a tested range*, not bounded
*in the limit*. Epoch 27 opened on that sentence and on nothing else.

## The bound fails four-fold past where the last epoch stopped looking

`branchAE_breaking_point.py` / `.out.txt` — contour, precision (8 digits) and sample count (400)
all held fixed and printed, only the crowding varied:

    n         128       256       512       1024      2048      4096
    spacing   0.0155    0.00778   0.00390   0.00195   0.000976  0.000488
    error     0.00386   0.0881    0.4528    1.304     3.056     6.587
    verdict   ok        ok        BREAK     BREAK     BREAK     BREAK

**The break is at n = 512** — four times beyond epoch 26's last tested point. That epoch's closing
claim is retracted (RR55).

**Law: a claim of boundedness is tested past the point of failure, or it is reported as bounded
UP TO the largest value tested — never as bounded.**

## The retraction was drawn too wide, and the campaign caught that too

Epoch 26 had bundled two variables. Separated one at a time (`branchAE_which_axis.py` / `.out.txt`,
n = 1024, expected 1024):

    precision varied, sampling fixed:   8, 15, 25, 40 digits -> error 1.30363 at ALL FOUR
    sampling varied, precision fixed:   400 / 1600 / 6400    -> error 1.304 / 0.0882 / 5.7e-6

**Precision is inert. Sampling binds.** So epoch 26's precision finding stands, and only the
sampling half is refuted. Kernel-sealed (`rh-retraction-cone-no-wider-123`, **empty axiom
footprint**): refuting a conjunction while one conjunct survives refutes only the other. RR55's
cone is narrowed (RR56) — the record repaired in the direction of *more* accuracy, not less.

## The exact cost law

`branchAE_scaling_law.py` / `.out.txt` — minimum samples for a correct count, located by doubling:

    n          32     64     128    256    512    1024
    min NP     50     100    200    400    800    1600
    NP / n     1.5625 1.5625 1.5625 1.5625 1.5625 1.5625

**Exactly linear**, the ratio identical at all six sizes across a 32-fold range. (The constant is
an artifact of the doubling grid; the linearity is not.)

For the object that is linear in `T log T`. And **linear is optimal** — an instrument that must
produce a count of n objects cannot cost less than something growing with n. So the campaign's
best instrument has *reached the optimum for its class* and is still polynomial, which moves the
sealed dichotomy off the campaign's ingenuity and onto the class of counting instruments itself.

**The route never attempted: decide the property without producing a count.**

## Deciding without counting — the right shape, found and lost in four rounds

Counting costs ~n because it resolves n objects. A decision needs one bit. The classical no-count
decider is a **positivity test**: all roots real iff the Hermite form is positive semidefinite, and
Cholesky **exits at the first bad pivot** without ever computing a spectrum.

`branchAE_decider.py` / `.out.txt` — complex pair fixed, only n varied:

    n              6    10   16   24   32
    exit pivot     3    5    9    10   10        (a count would need n)
    all-real controls: correct at 6 and 16 — FALSE ALARM at 32

The control arm convicted it unsound in the round it was proposed. One measurement separated the
cause (`branchAE_conditioning.py` / `.out.txt`) — identical configuration, precision the only
variable:

    digits    40    80    160   320   640
    verdict   FALSE ALARM   none  none  none  none

**The criterion is sound; the arithmetic was not.** Kernel-sealed
(`rh-early-exit-bounded-cost-124`, **third empty axiom footprint**): a procedure whose cost is its
exit index has bounded cost whenever that index is bounded. For the first time in twenty-seven
epochs the campaign held an instrument whose *shape* satisfies the dichotomy's escape clause.

It declared that as **bounded up to the tested ranges** — five sizes and sixteen-fold precision —
per the law written in this epoch's first round. The next round tested past both
(`branchAE_decider_pushed.py` / `.out.txt`):

    n              32   48   64   96   128
    exit index     10   12   13   16   19      GROWING, not saturating
    min digits     80   80   160  320  -       QUADRUPLING as n triples

**Both claims fail.** RR57 narrows the reading: the asymmetry is real - the exit index is far below
n at every point - and the instrument is **not bounded**, so the escape clause is satisfied in form
and in nothing else.

**The law written in round 1 of this epoch has now refuted a claim of the previous epoch and a
claim of its own, one round after each was made.** Declaring boundedness at the edge of a tested
range is a recurring defect of this campaign, and the law catches it reliably.

## What the exit index actually tracks, and the exact law

The refutation of round 9 attributed the index's growth to **size**. It is mostly **position**
(`branchAE_index_position.py` / `.out.txt`) — n and precision held fixed, only the pair moved:

    pair position   0.5   2.0   5.0   8.0   9.5
    real roots below  2    13    32    47    61
    exit index        6    13    17    13     9      peaked at the center, smallest at both edges

Nearly a tripling from edge to center at fixed size. The residual size dependence, measured at the
center across five doublings (`branchAE_cost_law.py` / `.out.txt`):

    n            16    32    64    128   256
    exit index   8     13    17    21    25
    increment          5     4     4     4

**Exactly four per doubling** from n = 32 onward — `index = 4 log2(n) - 7` at four consecutive
sizes exactly, while the power normalization drifts by a third and settles nowhere. Kernel-sealed
(`rh-constant-increment-is-log-125`) that a constant increment per doubling **is** the logarithmic
form, so the four rows establish the law's shape rather than fitting a curve to it.

## The cost ladder, and the theorem that flattens it

Twenty-seven epochs have produced three measured cost laws, each with an exact constant:

    the squared margin      (epochs 22-26)
    the linear count        NP/n = 1.5625, identical at six sizes
    the logarithm of count  +4 per doubling, exact at four sizes

And the campaign's own seal from epoch 26 (`rh-order-irrelevant-to-dichotomy-121`) says **all
three carry the same verdict**. The entire improvement is proved verdict-neutral by our own hand.

The route is exhausted in a precise sense: every remaining improvement to it is one the campaign
has already proved cannot change the answer. Only a **bounded**-cost instrument remains, and none
has been exhibited in twenty-seven epochs.

## The distribution was the unexamined variable, and it collapses the route

The exact `+4 per doubling` law was measured on one random family. With the root distribution held
fixed in *shape* across sizes (`branchAE_edge_clean.py` / `.out.txt`), the centre increments read
4, 4, **2**, 4 — so RR58 retracts the exactness claim: the cost law is a property of the instrument
**on a family**, never of the instrument.

Then the campaign used the object's own distribution for the first time — the real zeta ordinates
(`branchAE_object_distribution.py` / `.out.txt`). The index jumped 14 -> 30 in one doubling (against
+4 on the random family), and read NONE at n = 64 and 128 within a 40-pivot cap. Kernel-sealed
(`rh-cap-is-not-absence-126`, **fourth empty axiom footprint**) that a property absent below a cap
can hold above it — so those readings are **truncations**, not absences, and the finding stood as a
lower bound.

Closing it at the full cap (`branchAE_object_full_cap.py` / `.out.txt`):

    n              16    32    64
    exit index     14    30    62
    n - 2          14    30    62      exact at all three

**The decider consumes every pivot.** On the object's own distribution its cost is exactly linear —
identical to the counting route's. The early-exit asymmetry that made this the campaign's first
instrument of the dichotomy's shape is **exactly zero where it would be used**.

Thirteen rounds of instrument work on artificial families, reduced to nothing by one measurement on
the real one. The **distribution** was an unexamined variable, exactly as direction, scale and
proxy were before it — and the campaign's own proxy theorem covered this case the whole time.

## The collapse was misattributed too — it is margin blindness in a scale costume

"The distribution was the unexamined variable" was itself wrong. Separating scale from shape
(`branchAE_scale_vs_shape.py` / `.out.txt`), n = 32, index vs n-2 = 30:

    ordinates, own range [14,101]       30 = n-2
    same ordinates rescaled to [0,10]   15
    EVEN roots on [14,101]              30 = n-2
    EVEN roots on [0,10]                15

**Shape is irrelevant; scale decides.** And since the planted imaginary part was held at 0.5 while
the scale moved tenfold, the variable that actually changed is the margin *relative* to the root
scale (C12).

Confirmed exactly (`branchAE_relative_margin.py` / `.out.txt`) — scale and imaginary part varied
together so the ratio is fixed down each column:

    S \ r      0.05   0.02   0.01   0.005  0.002
    10         15     26     30     30     30
    40         15     26     30     30     30
    160        15     26     30     30     30
    640        15     26     30     30     30

Every column constant across a **64-fold** scale range. The exit index is a function of the
**relative margin alone**, and it saturates at n-2 once that margin falls below 1/100. The
decider's advantage is exactly zero for small violations.

**Five instruments, one defect.** Kernel-sealed (`rh-threshold-instrument-misses-127`): an
instrument useful only above a positive threshold misses a violation at half that threshold. The
campaign's recurring pattern is now a proved obstruction.

## The one object that escapes both seals

The seal's own boundary points at an instrument with **no** threshold. Epoch 26's discriminant
vanishes like `margin^2` — continuously, never cut off — and was set aside for *parity*
blindness. Using its **magnitude** instead of its sign removes the parity problem too
(`branchAE_thresholdless_witness.py` / `.out.txt`), all-real control computed first:

    margin     1 pair      2 pairs      4 pairs
    1.0        0.812       0.00517      3.65e-6
    0.1        8.41e-4     1.13e-9      9.30e-20
    0.001      8.16e-8     1.01e-17     7.00e-36

Smooth to zero for odd and even counts alike, reacting **most** strongly to the even counts the
sign was blind to. The only object the campaign holds that escapes both of its own fatal seals.

And a continuous witness decides nothing without a **floor** — how small the magnitude can be on
an all-real configuration. That floor is set by the closest pair of real roots. **It is the
separation bound, in its sixth representation.**

## The floor is harder than the campaign named it — then normalization pays

The obstruction was filed as "the separation bound, sixth representation". Measured
(`branchAE_floor_raw.py` / `.out.txt`), minimum separation held fixed and everything else varied:

    s        min |D| over 200 draws   max |D|      max/min
    1e-1     0.102                    9.45e+27     9.2e+28
    1e-2     1.65e-10                 1.02e+25     6.2e+34
    1e-3     1.63e-12                 4.17e+21     2.6e+33

**Thirty orders of spread at a fixed separation.** No floor follows from the separation at all -
the sixth obstruction is not a repetition of the first five but a **strictly harder** object.
**Law: an obstruction is filed by its measured shape, never by its resemblance to an earlier one —
resemblance hides a strengthening.**

Then the missing piece: the round-24 witness was **normalized**, and the floor probe had dropped
that (`branchAE_floor_normalized.py` / `.out.txt`):

    s        min ratio   max ratio    spread
    1e-1     2.63        20260        7713
    1e-2     2.74        16645        6083
    1e-3     2.63        16649        6323

Thirty orders appeared to collapse to about four. **That was refuted by its own repair (RR59)** —
see below.

(SA14: the normalizer placed two real roots the *margin* apart, a near-degenerate member of the
comparison class, so the ratio's *direction* is unreadable while its *spread* is unaffected.
**Law: a normalizer must be a typical member of the comparison class.**)

## The route, in one sentence

Kernel-sealed (`rh-spread-gives-decision-128`): a witness bounded below on every real configuration
refutes reality wherever it falls under that bound. So the entire remaining distance is

> **a proved floor on the normalized discriminant over all real configurations.**

The campaign holds that floor as a four-order spread over 120 sampled draws. Its own boundedness
law — written in this epoch's first round, and already the executioner of two claims — forbids
treating a sample as a floor.

## The repair kills the result

SA14 had named the normalizer degenerate (two real roots placed the *margin* apart) and kept the
round's headline anyway, reasoning that the spread was unaffected. Applying the law and rebuilding
the normalizer as a **typical** class member — two real roots at the configuration's own local
spacing (`branchAE_floor_typical_normalizer.py` / `.out.txt`):

    margin     min ratio     max ratio     spread
    0.3        4.46e-6       2.19e+8       ~14 orders
    0.1        6.71e-10      1.07e+7       ~16
    0.03       5.75e-12      8.64e+5       ~17
    0.01       4.58e-13      9.50e+4       ~17
    0.003      3.96e-14      8.54e+3       ~17

**Fourteen to seventeen orders, and the spread WIDENS as the margin falls** — the opposite of the
previous round's finding on both counts. The four-order figure was the degenerate normalizer
compressing every configuration toward its neighbours. RR59 retracts the uncoupling claim; the
sealed decision rule and the obstruction's strengthening both survive.

**Law: when a self-audit finds an instrument defective, every number it produced is retested — the
audit's own judgment about which half survives is itself untested.**

The campaign's one surviving witness has **no floor in sight**, and the route stands exactly where
K861 left it: needing a bound over whole configurations, which is strictly harder than any
obstruction this campaign has faced.

## The compression is free, and it reveals the route was already dead

The witness's spread is 17 orders because `|D|` multiplies 28 pair factors. Taking the 28th root
compresses a product of varying factors into an average (`branchAE_compression.py` / `.out.txt`),
all-real control computed first:

    margin    min G(complex)  max G(complex)  spread(orders)   min G(all-real)
    0.3       0.677           10.13           1.175            1.300
    0.1       0.592           9.34            1.198            1.300
    0.03      0.534           8.56            1.205            1.300
    0.01      0.493           7.92            1.206            1.300
    0.003     0.452           7.27            1.206            1.300

Seventeen orders compress to **1.2**, exactly as the exponent predicts. And `max G(complex) = 10.13`
sits **above** `min G(all-real) = 1.300`.

The first reading was that compression bought spread at the cost of separation. Kernel-sealed
(`rh-monotone-compression-keeps-order-129`) that a monotone map preserves every order relation —
and the 28th root **is** monotone in `|D|`. So ordering by the compressed witness *is* ordering by
the raw one:

> **The compression cost nothing. The separation was never there.** The complex and all-real
> classes **overlap** in the raw witness too — which the 17-order spread had hidden (C13).

The floor that `rh-spread-gives-decision-128` consumes therefore **does not exist** for this
witness. The route is **closed**, not unfinished.

What a seal did that a measurement could not: one line of order theory turned an existing table
into a conclusion it was never run to test.

(The overlap is established on the sampled configurations; extending it to all of them needs the
samples to be representative, which the campaign has not shown.)

## The closure survives the campaign's suspicion of its own discipline

The overlap had been measured by comparing a complex-pair configuration against a **different**
random all-real one — two variables at once, which is the campaign's own proxy error in its sixth
possible appearance. The paired test (`branchAE_paired_overlap.py` / `.out.txt`) compares each
configuration against **itself** with the pair made real:

    margin    complex < its own real partner    worst ratio
    0.3       92 / 200                          2.19e+8
    0.1       165 / 200                         1.07e+7
    0.03      187 / 200                         8.64e+5
    0.01      193 / 200                         9.50e+4
    0.003     196 / 200                         8.54e+3

**Never 200 of 200.** The witness fails even at the strongest comparison the campaign can build,
so the overlap is genuine and the closure holds — the suspicion of a proxy error was itself wrong,
and testing it cost one round and *strengthened* the result.

One real observation survives: the failures **concentrate at large margins**, falling from 108 to
4 out of 200 as the margin drops a hundredfold. That is the opposite of this campaign's usual
defect — and 4 failures still kill soundness.

## Where epoch 27 stands

That declaration was **voided and then re-established** — see below.

## The closure voided, then re-earned

Characterizing the failures (`branchAE_failure_location.py` / `.out.txt`) — nearest-base-root
distance in local spacings, split by outcome:

    margin    #fail   fail: min/median/max d      pass: min/median/max d
    0.3       108     0.021 / 0.524 / 5.64        0.0023 / 0.212 / 1.81
    0.003     4       0.495 / 0.500 / 0.504       0.0023 / 0.371 / 5.64

At the smallest margin **all four failures sit between 0.495 and 0.504** — exactly half a local
spacing, which is precisely where the normalizer placed its own two roots and therefore exactly
where it **collides** with a base root. Kernel-sealed (`rh-closure-void-on-invalid-domain-130`,
**fifth empty axiom footprint**): a closure resting on failures located where the comparison is
invalid is void on the valid domain. **RR60 retracted the closure and the "no live route"
declaration.**

Rebuilt with a normalizer that cannot collide by construction — real pair at `c ± d0/4`, with the
minimum gap printed as proof of validity (`branchAE_collision_free.py` / `.out.txt`):

    margin    complex < its own real partner   min normalizer gap   worst ratio
    0.3       18 / 200                         4.06e-4              2.25e+12
    0.1       114 / 200                        4.06e-4              2.81e+9
    0.03      169 / 200                        4.06e-4              2.10e+6
    0.01      189 / 200                        4.06e-4              3.90e+3
    0.003     197 / 200                        4.06e-4              19.1

Still never 200 of 200. **The closure is re-earned on a comparison the campaign has proved
valid** — closed for a sound reason rather than a defective one.

What survives as a real observation: the worst ratio collapses from 2.25e+12 to **19.1** and the
failures from 182 to **3** as the margin falls a hundredfold. The witness *approaches* separation
as the margin vanishes, without reaching it. (The normalizer is tighter than typical, a bias that
makes the witness look worse — so the closure is conservative.)

**Law: a result that survives a strengthening test is not thereby safe — the strengthening tests
the result, never the instrument that produced it.**

## Live in the regime that matters — then decomposed, and closed for good

Pushing the margin three more decades (`branchAE_small_margin_limit.py` / `.out.txt`), normalizer
collision-free with the gap printed at every row:

    margin     failures / 200    worst ratio
    0.003      3                 19.1
    0.001      1                 1.077
    0.0003     0                 0.0882
    0.0001     0                 0.00972
    0.00003    0                 0.000874
    0.00001    0                 9.71e-5

**Zero failures in 800 draws** below 3e-4, worst ratio four orders under the threshold. RR61: the
closure was right for large margins and **wrong for the only regime the target inhabits**. The
route was live exactly where it needed to be.

For one round. Decomposing `|D|` into the suspect pair's **own** factor and everything else
(`branchAE_decomposition.py` / `.out.txt`), one fixed configuration, margin the only variable:

    margin      ratio_total    ratio_own=(im/e)^2   ratio_cross
    0.003       1.001e-4       8.004e-5             1.2505812
    0.0003      1.001e-6       8.004e-7             1.2505595
    0.00003     1.001e-8       8.004e-9             1.2505593
    0.000003    1.001e-10      8.004e-11            1.2505593

**The cross factor is constant to seven digits across a thousandfold margin change.** Every bit of
the response sits in the pair's own term. Kernel-sealed
(`rh-factored-witness-carries-only-own-131`): a witness factoring as `own × constant` determines
`own` and carries nothing else.

> **The witness is equivalent to measuring the suspect pair's separation directly.** It can never
> find a pair the campaign has not already located.

The route closes on a **proved information statement**, not on a measured failure rate.

**Law: a separation is decomposed before it is believed — a quantity can separate perfectly while
carrying no information beyond the thing being separated.**

## Where every route stands

- **branch C** — refuted (criterion admits objects the target is false for)
- **branch B** — worked to its floor (blind at the margin)
- **branch D** — ceiling sealed against every improvement
- **branches A + E, joined** — closed by a proved information statement

Every route closed for a reason the campaign established, not for want of effort.

## The cause of six epochs of margin blindness, in three lines

Hunting a witness whose *cross* terms respond, the first candidate was the second moment of the
log-derivative on a closed contour (`branchAE_zero_function_probe.py` / `.out.txt`). Every reading
came back at ~1e-41 — the noise floor. That quantity is **identically zero** by residue
cancellation, derivable in one line. **Law: a candidate quantity is evaluated symbolically on the
simplest case before any probe is written — an identically-zero quantity yields a table of
plausible small numbers indistinguishable from a signal.**

Applying it (`branchAE_weight_orders.py` / `.out.txt`): the linear weight gives a difference of
**exactly zero**; the square weight gives 0.0052, matching the hand prediction `2(t²+e²)` exactly.
A singular weight's response *saturates* — but only because the complex pair collapses to a double
root while its comparison keeps two roots apart, the epoch's fourth normalizer defect.

The isolated comparison — **both** configurations collapsing to the same double root, real pair
`a±s` against conjugate pair `a±is` (`branchAE_first_order_agreement.py` / `.out.txt`):

    s        real sum      complex sum   |diff|     predicted 4u·s²/(u⁴-s⁴)
    0.1      2.02020202    1.98019802    0.040004   0.040004
    0.01     2.00020002    1.99980002    0.0004     0.0004
    0.001    2.000002      1.999998      4.0e-6     4.0e-6
    0.0001   2.00000002    1.99999998    4.0e-8     4.0e-8

Exact at every digit. And the reason is an identity, kernel-sealed
(`rh-pairs-agree-to-first-order-132`):

> `(a+s) + (a−s) = 2a` — **identical** for the conjugate pair
> `(a+s)(a−s) = a² − s²` versus `a² + s²` — differing by **exactly 2s²**

The two configurations differ in **one symmetric coordinate, at second order**. Every analytic
witness is a symmetric function of the roots. So **second order is a floor for the entire class**,
and the margin blindness measured independently in five instruments across six epochs is **one
structural fact** — three lines of algebra the campaign did not write until round 845.

Escaping it requires a **non-symmetric** witness, and an entire function is determined by its
zeros as a symmetric object.

**Target: OPEN.**

---

## Epoch 27 closed at round 50 (absolute 847)

The epoch opened on the one sentence epoch 26 ended with — *bounded across a tested range is not
bounded in the limit* — and refuted it in a single round by testing four-fold past where that
epoch stopped looking.

**What it built and lost.** A decider that exits at the first bad pivot: the campaign's first
instrument whose *shape* satisfies the sealed cost dichotomy. Its advantage measured, its
soundness convicted and rehabilitated, its cost law measured as `+4 per doubling`, then found to
be **exactly zero** on the object's own distribution — where the index is precisely `n-2` and the
early exit saves nothing. Two misattributions of that collapse (to size, then to distribution)
were each caught by the next round's separation; the real variable was the **relative margin**.

**What it closed.** The thresholdless, parity-free witness — the one object escaping both fatal
seals — was closed, voided on a measured defect of its own comparison, re-earned on a validated
one, reopened in the small-margin regime on 800 clean draws, and finally closed by decomposition:
its response is **entirely the suspect pair's own factor**, so it can never find a pair already
unknown.

**What it proved.** Six epochs of margin blindness in five independent instruments reduce to one
kernel-sealed identity: a real pair and a conjugate pair centred at the same point agree in the
first symmetric function exactly and differ in the second by exactly `2s²`. **Second order is a
floor for every symmetric witness.** Three lines of algebra, written at round 845.

**Ledger.** 10 kernel seals (receipts 123-132), four with **empty axiom footprints** — every one
of those a law about measurement. Six retractions, two narrowings, three corrections, three
self-audits. **Ten measurement laws**, each forged by a failure of the campaign's own and each
paying inside the epoch that wrote it.

Every route now closed for a reason the campaign established:
**C** refuted · **B** at its floor · **D** ceiling-sealed · **A+E** closed by information.

**Target: OPEN.**
