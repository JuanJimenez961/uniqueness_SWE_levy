# A guide to the Lean formalization

[Read the notes](PLC.pdf) · [Run the examples](Guide.lean) · [View the certificate](REVIEW.md) · [Return to the README](README.md)

Start with the five displays (A)–(E) on [the first numbered page](PLC.pdf#page=2).
They give the equation, the stopping times and the three moment conditions.
The cover is PDF page 1. All page links below count the cover.

## Run the examples

From the folder containing [`lakefile.toml`](lakefile.toml), with
[Elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build WavePLC
lake env lean Guide.lean
```

Open [Guide.lean](Guide.lean) in a Lean editor to inspect the output next
to the code. A `#check` prints a statement. An `example` asks Lean to
verify a proof. A `#print axioms` lists the logical axioms on which a
declaration depends.

- [Example 1](Guide.lean#L30) applies Theorem 3.1(a) once. The resulting
  field has both a second and a fourth stopped moment. A competitor's
  bound at two suffices for uniqueness.
- [Example 2](Guide.lean#L44) applies Theorem 3.1(b) at $p=1$.
  The small-jump first moment must be finite. The premise $1<1$ is
  false, so the example imposes no extra equation on the drift.

A useful normalization check is
[`WavePLC.Examples.line_example`](WavePLC/Examples/Constant.lean#L47)
or [`WavePLC.Examples.plane_example`](WavePLC/Examples/Constant.lean#L61).
With unit drift, zero jump measure, zero data and $\sigma=1$, the solution
is $t^2/2$. Indeed the spatial integral of the kernel at lag $r$ is $r$
by [equation (2.14)](PLC.pdf#page=8) at power one.

## Read a statement

In [Theorem 3.1(a)](WavePLC/Statements.lean#L42), `Z : Noise 1 P` fixes the
noise on the given probability space. The proof produces one field `u`.
The order of the quantifiers is important. The existence of `u` comes
before the quantifier over moment exponents. The field can therefore be
used at every finite exponent $p\ge2$.

| In the notes | In Lean | Meaning |
| --- | --- | --- |
| The Lévy basis in [(1.3)](PLC.pdf#page=3) | [`LevyIntegration.Noise`](https://github.com/JuanJimenez961/levy-integration-lean/blob/2ec8aeba8576a49f6a1e38d7976465952ac53681/LevyIntegration/Noise.lean) | A given filtered probability space with an adapted Poisson measure, independent future counts, drift and Lévy measure. |
| Initial data | [`DataOne` and `DataTwo`](WavePLC/Initial/Data.lean#L25) | The hypotheses on displacement and velocity. [`free`](WavePLC/Initial/Data.lean#L34) constructs $w$. |
| $(t,x)$ and $u(t,x,\omega)$ | [`Point` and `RF`](WavePLC/Geometry.lean#L18) | A space-time point `a` and evaluation `u (a,ω)`. |
| Mild equation [(1.12)](PLC.pdf#page=4) | [`DaniellMild`](WavePLC/Daniell.lean#L31) | Predictability and the extension of the integral from simple fields, separately at each output. |
| $\tau_N(D)$ in [(B)](PLC.pdf#page=2) | [`tau`](WavePLC/Stopping.lean#L126) and [`before`](WavePLC/Stopping.lean#L21) | A stopping time with value `⊤` if the cutoff is never exceeded. The comparison event includes equality at the fixed time. |
| Stopped bound [(C)](PLC.pdf#page=2) | [`InClass`](WavePLC/Equation.lean#L73) and [`OnDomains`](WavePLC/Domains.lean#L25) | The constructed field satisfies the bound for every nonempty bounded set. Testing competitors on bounded open connected domains suffices. |
| Planar exponent [(D)](PLC.pdf#page=2) | [`SmallJumps`](WavePLC/Index.lean#L29) | The small-jump moment and the drift condition below one. The planar theorem separately requires $p<2$. |
| Other stopping times [(E)](PLC.pdf#page=2) | [`OtherClocks`](WavePLC/Equation.lean#L83) and [`BoundedOn`](WavePLC/Equation.lean#L69) | The clocks are stopping times, almost surely nondecreasing and eventually above every finite time. The moment bound is uniform on each fixed ball. |
| Equality of solutions | [`Modification`](WavePLC/Equation.lean#L66) | First fix $a=(t,x)$. The two random variables at $a$ then agree almost surely. The null set can depend on $a$. |

## Find the proofs

The following tables link the 44 distinct theorems named in
[Appendix B.1](PLC.pdf#page=19) to their source lines. Prefix each name
by `WavePLC.` after `import WavePLC`. The [claims file](claims.yaml) gives
the full names. The [stamp file](stamps.yaml) pairs them with the
LaTeX labels and the coverage judgments.

### Main results

| PLC reference | What Lean checks | Declaration in `WavePLC` |
| --- | --- | --- |
| [Theorem 3.1](PLC.pdf#page=2) | Existence and uniqueness for the given dimension and exponent. | [`SPA.theorem_3_1a`](WavePLC/Statements.lean#L42), [`SPA.theorem_3_1b`](WavePLC/Statements.lean#L91) |
| [Remark 3.2](PLC.pdf#page=2) | Restricted solutions and agreement at every fixed point of the backward region. | [`SPA.remark_3_2_one`](WavePLC/Statements.lean#L62), [`SPA.remark_3_2_two`](WavePLC/Statements.lean#L127) |
| [Theorem 3.3](PLC.pdf#page=2) | Comparison when the other solution uses different stopping times. | [`SPA.theorem_3_3_one`](WavePLC/Statements.lean#L73), [`SPA.theorem_3_3_two`](WavePLC/Statements.lean#L139) |
| [Remark 3.4](PLC.pdf#page=16) | The spatial stopping times and conditional comparison with the solution from Section 2. | [`spatial_clocks`](WavePLC/SpatialClock.lean#L135), [`SPA.remark_3_4_one`](WavePLC/SpatialClock.lean#L164), [`SPA.remark_3_4_two`](WavePLC/SpatialClock.lean#L178) |

### Geometry, clocks and integration

For $0\le s\le T$, the slice $K^D(s)$ consists of points within
distance $T-s$ of $D$. If $(t,x)$ is in the region and a point $(s,y)$
can affect it, then $\operatorname{dist}(y,D)\le |y-x|+\operatorname{dist}(x,D)\le T-s$.
Thus iteration stays inside the same region. The stopping time looks for
large jumps in the **fixed** spatial set $K^D(0)$.

| PLC reference | What Lean checks | Declaration in `WavePLC` |
| --- | --- | --- |
| [(B)](PLC.pdf#page=2) | The time-zero convention, the stopping-time property and eventual escape. | [`tau_eq_paperClock`](WavePLC/ClockFormula.lean#L28), [`tau_stopping`](WavePLC/Stopping.lean#L129), [`tau_escape`](WavePLC/Stopping.lean#L175) |
| [(1.11)](PLC.pdf#page=4) | The free wave is measurable and locally bounded on the time slab. | [`DataOne.freeWave`](WavePLC/Initial/One.lean#L82), [`DataTwo.freeWave`](WavePLC/Initial/Two.lean#L74) |
| [(1.12)](PLC.pdf#page=4) | Bounded space-time support for the simple tests gives the same mild equation. | [`Appendix.boundedMild_iff`](WavePLC/Appendix/Extension.lean#L125) |
| [(2.4)](PLC.pdf#page=5) | The closed region contains the past of each of its points. | [`Domain.backward_closed`](WavePLC/Geometry.lean#L81) |
| [(2.10)](PLC.pdf#page=7) | The survival probability and the possibility of equal consecutive clocks. | [`tau_survival`](WavePLC/FirstJump.lean#L104), [`tau_tie_positive`](WavePLC/ClockFormula.lean#L90) |
| [(2.12)](PLC.pdf#page=7) | Enlarging the domain can only hasten a stop. Raising the threshold can only delay it. | [`tau_domain`](WavePLC/Stopping.lean#L133), [`tau_mono`](WavePLC/Stopping.lean#L141) |
| [(2.14)](PLC.pdf#page=8) | The spatial integrals of powers of the wave kernels. | [`greenOne_power`](WavePLC/Initial/One.lean#L30), [`greenTwo_mass`](WavePLC/Radial.lean#L95) |
| [(2.16)](PLC.pdf#page=8) | A predictable version of the stochastic convolution at each integrable output. | [`chong_lemma_6_2`](WavePLC/ChongDaniell.lean#L86) |
| [Lemma 2.1, (2.17)](PLC.pdf#page=8) | Existence and the convolution bound, with one constant for fixed noise, cutoff, time horizon and power. | [`Cutoff.convolution_one`](WavePLC/Cutoff/Convolution.lean#L99), [`Cutoff.convolution_two`](WavePLC/Cutoff/Convolution.lean#L104) |

[Chong's Lemma 6.2](https://arxiv.org/pdf/1407.8092#page=26) concerns
predictable versions. The corresponding Lean statement uses an extended
real field. At each integrable output it agrees almost surely with every
representative of the integral. One may set its nonfinite values to zero
there without changing the resulting random variable almost surely.

### Construction and comparison

| PLC reference | What Lean checks | Declaration in `WavePLC` |
| --- | --- | --- |
| [(3.2)](PLC.pdf#page=11) | The restricted Picard sequence and the unique solution at fixed cutoff. | [`Cutoff.fixed_cutoff_one`](WavePLC/Cutoff/Iteration.lean#L142), [`Cutoff.fixed_cutoff_two`](WavePLC/Cutoff/Iteration.lean#L157) |
| [(3.5)](PLC.pdf#page=12) | Factorial bounds on increments and approximation errors, with unspecified finite constants. | [`Cutoff.successive`](WavePLC/Cutoff/Iteration.lean#L66), [`Cutoff.error`](WavePLC/Cutoff/Iteration.lean#L75) |
| [(3.14)](PLC.pdf#page=13) | Iteration forces the stopped difference to vanish. The displayed constants have partial coverage. | [`factorial_bound`](WavePLC/Iteration.lean#L112), [`DifferenceStep.fixed_zero`](WavePLC/Iteration.lean#L129) |
| [(3.15)](PLC.pdf#page=13) | Different cutoff levels agree before the earlier stopping time at a fixed observation. | [`Cutoff.consistent_on_slab`](WavePLC/Cutoff/Slab.lean#L78) |
| [(3.16)](PLC.pdf#page=14) | Predictability of the pasted solution and its agreement with each cutoff on the relevant event. | [`Cutoff.predictable_paste`](WavePLC/Cutoff/Paste.lean#L95), [`Cutoff.paste_agrees`](WavePLC/Cutoff/Paste.lean#L100) |
| [(3.23)–(3.24)](PLC.pdf#page=15) | Consistency on nested regions and the full-space construction. | [`Cutoff.nested`](WavePLC/Cutoff/Exhaustion.lean#L32), [`Cutoff.Family.construct`](WavePLC/Cutoff/Representation.lean#L44) |

The last step in uniqueness needs a bound throughout the cone.
[`unique_on_domains`](WavePLC/Domains.lean#L32) chooses a larger ball
containing the cone's whole spatial projection. Its earlier stopping
time makes both local moment estimates available on the original cone.

### Stopping the stochastic integral

| PLC reference | What Lean checks | Declaration in `WavePLC` |
| --- | --- | --- |
| [(A.2)](PLC.pdf#page=17) | Pull an event known at the start of an interval through the integral. | [`Appendix.multiplier`](WavePLC/Appendix/Multiplier.lean#L38) |
| [Lemma A.1, (A.3)](PLC.pdf#page=17) | Keep the indicator of the observation event outside and stop the input at the integration time. | [`Appendix.stop_at_input`](WavePLC/Appendix/Stopping.lean#L38) |
| [(A.6)](PLC.pdf#page=18) | Bound the omitted part in the Daniell mean, pass to zero and recover the full integral. | [`Appendix.stopped_mean_le`](WavePLC/Appendix/Stopping.lean#L65), [`Appendix.stopped_mean_limit`](WavePLC/Appendix/Stopping.lean#L83), [`Appendix.remove_stopping`](WavePLC/Appendix/Stopping.lean#L107) |
| [(A.7)](PLC.pdf#page=18) | Integrability after deleting or restoring finitely many jumps, and the exact difference of the integrals. | [`Appendix.cutoff_exists_iff`](WavePLC/Appendix/Deletion.lean#L35), [`Appendix.delete_jumps`](WavePLC/Appendix/Deletion.lean#L44) |
| [(A.8)](PLC.pdf#page=18) | Comparison of the full and truncated integrals at each fixed observation time. | [`Appendix.local_identity`](WavePLC/Appendix/Deletion.lean#L74) |

Stopping an input at $s\le\eta$ keeps it predictable. In contrast,
the event $t\le\eta$ for an observation time $t>s$ need not be known
at $s$. This is why the outer indicator in [(A.3)](PLC.pdf#page=17)
stays outside the stochastic integral.

## Where the proofs differ

- **Moments.** The written proof invokes the general BDG inequality in
  [(2.25)](PLC.pdf#page=9). The Lean proof derives the required estimate
  directly. Above power two it uses [higher moments](WavePLC/High)
  and [interpolation](WavePLC/High/Interpolation.lean).
- **Iteration.** The formal estimates give the factorial decay and limit
  needed for uniqueness. They leave the particular choices of constants
  in [(3.5)](PLC.pdf#page=12) and [(3.14)](PLC.pdf#page=13) to the text.
- **Stopping.** The notes round a stopping time up on a grid.
  [The Lean argument](WavePLC/Appendix/Stopping.lean#L38) uses locality
  of the integral on the observation event.

The [certificate](REVIEW.md) describes the scope of these differences.
For the correction of the filtration convention, the endpoint at the
first large jump and the comparison of integral definitions, see the
[mathematical audit](AUDIT.md).

## Reproduce the verification

The pinned toolchain is [Lean 4.36.0](lean-toolchain).
[`lake-manifest.json`](lake-manifest.json) identifies the exact
dependency revisions. Use the repository root as the working directory.
The initial dependency download requires network access.

### 1. Verify the library and examples

```sh
lake exe cache get
sh scripts/verify.sh
```

[`verify.sh`](scripts/verify.sh) builds the library, runs
[`Audit.lean`](Audit.lean) and checks [`Guide.lean`](Guide.lean).
The audit checks the import graph and every declaration owned by
WavePLC or the imported LevyIntegration modules. It rejects new axioms
and dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

### 2. Check the statements and review record

The extended checks use Git, Python 3.11 or later, PyYAML and
[`lean-pkg` 0.33.0](https://github.com/lean-pkg/lean-pkg/tree/c160a4b878288bfeaa75a2e786ca8f5febc2edae).
For a new Python environment on macOS or Linux, run

```sh
python3 -m venv ../waveplc-venv
. ../waveplc-venv/bin/activate
python3 -m pip install 'lean-pkg @ git+https://github.com/lean-pkg/lean-pkg.git@c160a4b878288bfeaa75a2e786ca8f5febc2edae'
sh scripts/check.sh
```

[`check.sh`](scripts/check.sh) includes step 1 after the cache download.
It also checks the claims, the paper correspondence, the local proof
receipt, and the name and defining module of every theorem in the table.
The [negative tests](scripts/test-stamps.py) exercise eight deliberately
incorrect copies of the notes in memory. The [review check](scripts/check-review.py)
compares the published proof text and Lean sources with the original
review lists. See [the audit](AUDIT.md#local-build-receipt) for the
limits of the offline checks.

### 3. Replay the kernel and export the proof terms

```sh
lake env leanchecker --fresh --verbose WavePLC
sh scripts/verify-export.sh
```

The first command replays the imported declarations in a fresh kernel.
The [export script](scripts/verify-export.sh) sends the same terms and
dependencies to Lean, NanoDa and con-leche. These checks may take several
minutes. The [build transcript](.lean-receipts/e10a3a41424b-local-20261221T004627Z-verify.redacted.log)
records the results for `e10a3a41424b`.

### 4. Check the publication files

Before making local edits, run either command in the relevant environment.

```sh
shasum -a 256 -c SHA256SUMS
```

On systems with GNU coreutils, the corresponding command is
`sha256sum -c SHA256SUMS`. The hashes cover the publication files
apart from the checksum list itself. A different TeX installation or
build date can change the PDF bytes.

To typeset the illustrated notes without changing the distributed PDF,
run the following from the repository root with pdfLaTeX installed.

```sh
mkdir -p .lake/notes
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=.lake/notes PLC.tex
done
```

Open `.lake/notes/PLC.pdf` and follow a margin stamp to
[Appendix B.1](PLC.pdf#page=19). Click the equation number there to return.
The [certificate](PLC.pdf#page=22) gives the degree of formalization,
the differences between the proofs and the scope of the review.
