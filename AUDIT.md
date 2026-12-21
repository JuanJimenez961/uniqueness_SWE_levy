# Proof audit for Section 3

The existence and uniqueness conclusions of Theorems 3.1 and 3.3 hold in
the stated classes of predictable mild solutions. Remark 3.2 follows on the
whole backward region. Remark 3.4 is a comparison with a given solution
of Section 2. The argument below spells out the points where the proof
needs care.

The source is [Jiménez, SPA 178 (2024), 104479](https://doi.org/10.1016/j.spa.2024.104479).
The observations about individual displays refer to the
[version 2 manuscript](https://arxiv.org/pdf/2310.05907v2#page=17).
Equation numbers below refer to [PLC.pdf](PLC.pdf). The table in
[Appendix B.1](PLC.pdf#page=19) gives the scope of each stamp. The
[Lean guide](LEAN_GUIDE.md) links each of the 44 declarations to
its defining line.

[The certificate](REVIEW.md) records the four main cases, the comparison
with the written proof and the limits of the blind review.

## What is being proved?

The input is a filtered probability space with a given homogeneous
pure-jump Lévy basis and deterministic drift. The
[definition of the noise](https://github.com/JuanJimenez961/levy-integration-lean/blob/2ec8aeba8576a49f6a1e38d7976465952ac53681/LevyIntegration/Noise.lean)
specifies the Poisson count law on disjoint future sets and its independence
of past events. A solution, a stochastic convolution estimate and a
predictable modification must all be constructed.

The [main statements](WavePLC/Statements.lean) quantify over the basis,
the initial data and the globally Lipschitz coefficient. The stochastic
integral in (1.12) is the extension in probability of integrals of simple
predictable fields. [`Appendix.boundedMild_iff`](WavePLC/Appendix/Extension.lean)
checks that bounded space-time supports give the same definition as
[`DaniellMild`](WavePLC/Daniell.lean) for these wave integrands.

- The fixed-point equation holds almost surely at each deterministic
  $(t,x)$. The same convention applies to equality of solutions.
  [`Modification`](WavePLC/Equation.lean) puts the quantifiers in this order.
- The initial displacement is attained at each fixed spatial point.
  The velocity is prescribed through (1.7). For example, if $d=1$,
  $u_0(x)=|x|$, $v_0=0$ and $\sigma=0$, then (1.8) gives $w(t,0)=t$.
  Its right derivative at zero differs from $v_0(0)$.
- Bound (C) is a supremum of stopped expectations. It may depend on the
  cutoff and the domain. Uniqueness uses that bound. No assertion about
  arbitrary solutions outside this class or simultaneous equality at
  uncountably many points is needed.

## Corrections and their effect

### The filtration in the source manuscript

The supplied [arXiv v2 manuscript](https://arxiv.org/pdf/2310.05907v2)
uses the future interval in part (iii) of the definition of an
$L^p$-random measure in Appendix A. Taken literally, this would make
the value on a deterministic future set both measurable with respect
to $\mathcal F_s$ and independent of it by the next definition. Such
a value would be almost surely constant. For instance, with $b=0$ and
$\nu=\delta_2$, the value on a future unit-volume set has the law of
twice a Poisson random variable with mean one.

The notes and Lean use the usual adapted convention. Counts up to $s$
are measurable with respect to $\mathcal F_s$, and counts of disjoint
future sets of finite intensity are jointly independent of $\mathcal F_s$.
This specifies the input used in the construction. The observation about
the interval concerns the supplied preprint. No claim is made about
the typeset journal version.

The [coverage file](coverage.yaml) records the filtered Poisson model as
an explicit input. Its classification concerns the hypotheses. The
conclusions of Theorems 3.1 and 3.3 in this model are fully proved.
For Lemma A.5 the correspondence is limited to the fixed-limit,
$L^0$ statement for the Section 3 basis and its truncations. Lemma A.1
of the notes states the needed identity for an integrable input.
The [exhaustion argument](WavePLC/Appendix/Stopping.lean)
separately recovers this integrability from the stopped integrals.

### The stopping times can coincide

For $0\le t\le T$, (2.10) gives

$$
\mathbb P(\tau_N(D)>t)=\exp\{-t|K^D(0)|\,\nu(|z|>N)\}.
$$

At $t=T$ this is the probability that $\tau_N(D)=\infty$. It is positive.
On that event $\tau_{N+1}(D)=\infty$ too. The strict inequality immediately
after the definition in Section 3 of the manuscript therefore fails.
Nondecreasing times suffice. Only finitely many marks of size greater than
one occur in the cylinder almost surely. The first level that removes none
of them can depend on the sample. For each fixed point, a **countable union**
of the events $\{t\le\tau_N(D)\}$ has probability one.

See [the first-jump law](WavePLC/FirstJump.lean),
[`tau_tie_positive`](WavePLC/ClockFormula.lean) and
[`tau_escape`](WavePLC/Stopping.lean). The code integrates over positive
times. [`tau_eq_paperClock`](WavePLC/ClockFormula.lean) identifies this
clock almost surely with (B), including the time-zero convention.

### The input must be evaluated at the earlier point

In the truncated equation in Step 1, the coefficient under the integral
is $\sigma(u^{(D,N)}(s,y))$ as in (3.1). Evaluation at $(t,x)$ could
depend on information unavailable at $s$. The initial Picard iterate
is the free wave. The indicator of $K^D(s)$ multiplies the entire input,
including when $\sigma(0)\ne0$.
See [`IsRestricted`](WavePLC/Restriction.lean) and
[`ConeIteration`](WavePLC/Cutoff/Iteration.lean).

### The two stopping indicators play different roles

Keep $\mathbf1_{\{t\le\eta\}}$ outside the integral in (3.12).
The predictable multiplier inside is $\mathbf1_{\{s\le\eta\}}$.
For a grid-valued stopping time, on $(r_i,r_{i+1}]$ the event
$\{\eta\ge r_{i+1}\}$ equals $\{\eta>r_i\}\in\mathcal F_{r_i}$.
This is the information needed to apply the multiplier property.

The approximation from below in the manuscript's Appendix A is not
available for an arbitrary stopping time. In (A.4) and (A.5), first cap
the time at $t$, then round **up** on finer dyadic grids. The indicators
decrease to the one for $(0,\eta]$, preserving its endpoint. Dominated
convergence gives (A.3). In Lean,
[`stop_at_input`](WavePLC/Appendix/Stopping.lean) obtains the same identity
directly from locality. [`multiplier`](WavePLC/Appendix/Multiplier.lean)
also verifies (A.2).

At a fixed time the equality case in $\{t\le\tau_N(D)\}$ costs a null
event by (2.10). At the random first deleted jump the two noise measures
can differ. [`local_identity`](WavePLC/Appendix/Deletion.lean) gives (A.8)
for a deterministic upper limit. The wave kernel itself uses only $s<t$.

### The comparison must cover the entire cone

A point outside $D$ can contribute at an earlier time. Inequality (2.4)
keeps every such point in $Q_T(D)$. To use the bound on closures in (C),
choose one open ball containing $K^D(0)$, as in (3.25). A radius strictly
larger than $R_D+T$ includes the boundary. Its stopping time is **earlier**
or equal. The stopping time in (B) records the first deleted
jump in that cylinder. For Theorem 3.3 take the minimum with the other
stopping time, as in (3.26).

With this one time $\eta$, set $Z(t,x)=\mathbf1_{\{t\le\eta\}}(u-v)(t,x)$.
If $A$ bounds its $p$-moment on the cone, each application of (3.13)
integrates the previous bound over one more ordered time. By (3.14),

$$
\mathbb E|Z(t,x)|^p \le A B^j \frac{t^j}{j!}\longrightarrow 0 .
$$

The finite constants can depend on the cutoff. The limit is taken in
$j$ first. Only then do we let the cutoff increase. In the range $p<1$
the correct constant in the two-term power bound is $1$ by subadditivity.
The factor $2^{p-1}$ used in the manuscript for this range already fails
with one summand zero. The notes use $2^{\max(p-1,0)}$ in (3.3).
See [the simplex calculation](WavePLC/Iteration.lean),
[comparison at one time](WavePLC/Uniqueness.lean) and
[uniqueness on bounded domains](WavePLC/Domains.lean).

### The pasted field must still have a stochastic integral

For each cutoff the stopped input agrees almost everywhere with the
corresponding truncated input by (3.19) and Tonelli's theorem.
Restoring the deleted jumps on a bounded cylinder adds a finite sum.
In (A.6) the error in the Daniell mean is bounded by the probability
that the stopping time precedes $t$. This proves integrability of the
full input before using (3.20). No uniform bound on the large jump sizes
is required. See [removal of stopping](WavePLC/Appendix/Stopping.lean),
[deletion and restoration](WavePLC/Appendix/Deletion.lean) and
[verification of the local equation](WavePLC/Cutoff/Local.lean).

## How to follow the proof in Lean

| Part of the expanded proof | Files and declarations to read |
| --- | --- |
| (1.6)–(1.11), the wave kernels and initial conditions | [Kernels](WavePLC/Kernel.lean), [velocity](WavePLC/Initial/Velocity.lean), [`DataOne.freeWave`](WavePLC/Initial/One.lean), [`DataTwo.freeWave`](WavePLC/Initial/Two.lean) |
| (2.1)–(2.8), nested cones and ordered times | [`Domain.backward_closed`](WavePLC/Geometry.lean), [`simplex_integral`](WavePLC/Iteration.lean) |
| (2.9)–(2.12), the remaining noise and first deleted jump | [`Cutoff.trim`](WavePLC/Cutoff/Noise.lean), [stopping times](WavePLC/Stopping.lean), [survival probability](WavePLC/FirstJump.lean) |
| (2.13)–(2.18), kernel integrals and moment bounds | [Radial integral](WavePLC/Radial.lean), [`Cutoff.convolution_one` and `Cutoff.convolution_two`](WavePLC/Cutoff/Convolution.lean), [`High.volume_all`](WavePLC/High/Interpolation.lean) |
| (2.19)–(2.31), proof of the moment bound | [Powers up to two](WavePLC/Estimate.lean), [doubling](WavePLC/High/Dyadic.lean), [intermediate powers](WavePLC/High/Interpolation.lean). The argument in Lean is described below. |
| (3.1)–(3.10), Picard iteration with a fixed cutoff | [`Cutoff.fixed_cutoff_one` and `Cutoff.fixed_cutoff_two`](WavePLC/Cutoff/Iteration.lean) |
| (3.11)–(3.15), agreement up to a common stopping time | [`DifferenceStep.fixed_zero`](WavePLC/Iteration.lean), [`Cutoff.until_unique`](WavePLC/Cutoff/Consistency.lean), [`Cutoff.consistent_on_slab`](WavePLC/Cutoff/Slab.lean) |
| (3.16)–(3.22), the local solution | [Predictable choice of level](WavePLC/Cutoff/Paste.lean), [`Cutoff.paste_restricted`](WavePLC/Cutoff/Local.lean) |
| (3.23)–(3.25), one field and uniqueness | [`Cutoff.nested` and `Cutoff.assemble_solves`](WavePLC/Cutoff/Exhaustion.lean), [`Cutoff.Family.construct`](WavePLC/Cutoff/Representation.lean), [`unique_on_domains`](WavePLC/Domains.lean) |
| (3.26)–(3.27), other stopping times | [`compare_other_clocks`](WavePLC/Uniqueness.lean), [`spatial_clocks`](WavePLC/SpatialClock.lean) |
| (A.1)–(A.8), Daniell mean, stopping and deletion | [Mean](WavePLC/Appendix/Mean.lean), [extension](WavePLC/Appendix/Extension.lean), [stopping](WavePLC/Appendix/Stopping.lean), [deletion](WavePLC/Appendix/Deletion.lean) |

### Where the arguments differ

Lean checks formal statements and proofs. The match between those
statements and the written proof is a separate mathematical check.

**Predictability.** The notes use [Chong's Volterra paper](https://doi.org/10.1007/s10959-015-0662-4),
[Lemma 6.2 of the preprint](https://arxiv.org/pdf/1407.8092#page=26).
[`chong_lemma_6_2`](WavePLC/ChongDaniell.lean) treats the homogeneous
pure-jump setting on the positive half-line. It applies to Borel kernels
vanishing for future inputs and predictable fields. It gives one
predictable version agreeing almost surely at each admissible section
with every representative of that integral. The value on inadmissible
sections is $+\infty$. The proof uses [measurable subsequences](WavePLC/Selection.lean),
[rectangles](WavePLC/Rectangles.lean) and [approximation](WavePLC/Chong.lean).
Every section used in the mild equation is proved admissible.

**Moment estimates.** The notes use the
[Burkholder–Davis–Gundy inequality, Theorem 1.1](https://arxiv.org/pdf/1308.2418#page=1)
for $p\ge1$ and subadditivity for $p<1$. The general inequality in
(2.25) is outside this formalization. Lean proves [Lemma 2.1](WavePLC/Cutoff/Convolution.lean)
for the actual truncated integral. The constant in (2.17) is chosen
before the domain, the input and the observation point. For each
$(t,x)$ with $0\le t\le T$, only $(0,T]\times\overline B_T(x)$
can contribute. Translation invariance gives the same volume for all
centres by `Cutoff.singleton_volume`. Finiteness of the right hand side
gives existence of the integral and the bound for every representative.
For powers above two, the proof starts with the
isometry, uses [a square identity](WavePLC/High/Square.lean) to
[double the power](WavePLC/High/Dyadic.lean) and evaluates the integral
just before each jump. For the bounded inputs used in this step,
[adaptedness](WavePLC/High/Past.lean) and approximation from the left
give a [predictable version](WavePLC/High/Bracket.lean) correct at every
time on one event of probability one. This lets us evaluate it at the
random jump times.

To reach $2<p<q$ for a
larger dyadic power $q$, split the input at height $r$. Use the second
moment above $r$ and the $q$-th moment below $r$. The
[scalar integral identity](WavePLC/High/Split.lean) recovers the $p$-th
moment on integrating in $r$. The constants are finite at each fixed
cutoff. In Lemma 2.1 the [Lean estimate](WavePLC/Cutoff/Convolution.lean)
fixes the filtered noise before choosing a constant uniform in the
domain, observation point and predictable input. The written proof
also shows that $T,N,p,b,\nu$ suffice to choose it. A common constant
over different probability spaces with those same characteristics
is not separately quantified in that Lean statement.

**Construction.** The existence proof for a fixed level uses
[Picard iteration](WavePLC/Picard.lean) for the trimmed basis with an
[exponential time weight](WavePLC/Weight.lean). On the cone these are
the iterates of the restricted equation. The
[fixed-cutoff theorems](WavePLC/Cutoff/Iteration.lean) also give the
factorial estimates for the increments and errors, uniform convergence
of the moment error and almost sure convergence at each point.
In (3.5) and (3.14) the formal proof gives finite constants independent
of the iteration number. The displayed choices of the constants belong
to the written proof. This explains the two **Partial** stamps.
[`DifferenceStep.fixed_zero`](WavePLC/Iteration.lean) proves the stopped
moment is zero. Theorem 3.1 uses the [pasted family](WavePLC/Cutoff/Representation.lean).
For the passage to the full noise, Lean checks admissibility by the
[stopped input integrals](WavePLC/Energy.lean). The notes use
[dominated convergence, Theorem A.1](https://arxiv.org/pdf/1711.07532#page=32)
and (A.6). The corresponding stopping and deletion identities are proved
in the [appendix modules](WavePLC/Appendix).

**Scope of the citations.** [Balan, ALEA 20 (2023), 463–496](https://doi.org/10.30757/ALEA.v20-16)
is credited for the fixed-cutoff equation and the difficulty with counting
large jumps over all of space, Theorem 2.8 and Remark 2.9. Path regularity
is outside this formalization. For Remark 3.4 the code verifies the
properties of the spatial stopping times and the comparison under the
bounds of Theorem 2.5. The construction of Section 2 is separate.
The [Blumenthal–Getoor index statement](WavePLC/Index.lean) concerns the
existence of a small-jump exponent below two. It leaves the endpoint
and any necessity question for the equation open.

## Reproduce the checks

Run from the repository root after obtaining the dependencies as in the
[README](README.md#full-protocol-in-appendix-b).

```sh
sh scripts/check.sh
lake env leanchecker --fresh --verbose WavePLC
sh scripts/verify-export.sh
```

1. [`check.sh`](scripts/check.sh) runs the `lean-pkg` checks below and
   [`verify.sh`](scripts/verify.sh). The latter also works on its own
   and checks the [worked examples](Guide.lean).
   [`Audit.lean`](Audit.lean) checks the source import graph. It examines
   declarations by their defining module, including helper declarations.
   It rejects added axioms and dependencies beyond `propext`,
   `Classical.choice` and `Quot.sound`. It prints the axioms of the main
   statements individually.
2. The `--fresh` command replays the library and its imports in a fresh
   Lean kernel environment. It may take several minutes.
3. The [export script](scripts/verify-export.sh) rebuilds and runs the
   audit, then [exports the named theorem declarations](scripts/Export.lean)
   and their dependencies. It runs `leanchecker --from-export`,
   [NanoDa with a three-axiom allowlist](scripts/nanoda.json) and
   `con-leche --verified` on the same export. Declaration counts may
   differ across checkers because they count generated records differently.

### Local build receipt

The [proof snapshot](.lean-receipts/source.commit) has revision
`e10a3a41424b36c125f28f97d042041a174ba0f6`. The build used an isolated
checkout, the pinned Mathlib artifacts and a fresh build of
`LevyIntegration` and `WavePLC`. The [transcript](.lean-receipts/e10a3a41424b-local-20261221T004627Z-verify.redacted.log)
records 69 WavePLC modules, 1,108 WavePLC declarations and 1,253
LevyIntegration declarations. The export starts from 629 named WavePLC
theorems and includes their dependencies. The transcript also records
the fresh kernel replay. The scan found zero proof
placeholders. The only axioms used are the three listed above.

The [receipt](.lean-receipts/e10a3a41424b-local-20261221T004627Z.json)
uses the `lower-receipt/1` format of [`lean-pkg` 0.33.0](https://github.com/lean-pkg/lean-pkg/tree/c160a4b878288bfeaa75a2e786ca8f5febc2edae).
[The receipt script](scripts/check-receipt.py) reconstructs the recorded
Git tree from the Lean sources, the scripts, dependency pins,
[claims](claims.yaml), [coverage](coverage.yaml), [stamp mapping](stamps.yaml)
and [review files](review). The check compares the tree and commit IDs,
the transcript digest and the receipt in a temporary repository. The
mapping binds each statement and the LaTeX through the end of the table.
The PDF and the verification pages cite the snapshot ID and are outside
the source snapshot. The [file hashes](SHA256SUMS) cover the complete
PDF, LaTeX source and guides. The stored evidence is local. There is
no comparator receipt or external attestation.

The offline coverage check validates the schema, the claim links and
the reuse of claims. It skips the comparator, compute receipts,
claim files at a published revision, definition sign-off and the
e-print baseline. The local receipt check passes six tests. Its
three skipped checks concern an optional extra evidence manifest,
a comparator receipt and a registry page in the README. These limits
matter when interpreting the stamp beside a theorem. The check of a
Lean proof and the review of its correspondence to the notes are
separate parts of the record.

[The stamp check](scripts/check-stamps.py) pairs the marks with their
rows and labels. It compares each status and declaration list against
the reviewed mapping and asks Lean to verify the kind and module of
each name. The [negative tests](scripts/test-stamps.py) reject eight
changes to the notes, including a swap of the main theorem references
and a promotion from partial to full coverage. The [review check](scripts/check-review.py)
reconstructs the masked illustrated text and Lean sources in a temporary
directory. It compares their file hashes with the [original review
records](REVIEW.md#blind-review-and-its-limits).
Matching the hypotheses and conclusions to the paper remains a
mathematical comparison. Appendix B records that comparison.

### Normalization

For a direct check of the normalization, take the basis with unit drift
and zero Lévy measure, zero initial data and $\sigma=1$.
[The two explicit examples](WavePLC/Examples/Constant.lean) integrate the
wave kernels, verify $u(t,x)=t^2/2$ in the mild equation, and identify
the solutions supplied by Theorem 3.1 with this field.
