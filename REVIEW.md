# Certificate of formalization and review

**Lean 4 kernel verification and blind multi-persona adversarial review**<br>
Stochastic wave equation driven by a Lévy basis in dimensions one and two<br>
21 December 2026 UTC · Local proof snapshot `e10a3a41424b`

**Lean proves all four main theorem cases** for the filtered Poisson model of
the [illustrated notes](PLC.pdf#page=22).
The four cases are Theorem 3.1 and Theorem 3.3, each in two dimensions.
The review found no fatal error in these results. Uniqueness means equality
almost surely at each fixed space-time point in the indicated class.

This is a local record of a kernel check and an AI-assisted mathematical
review. The reviews used separate contexts of GPT-6.3 Astra. No external
reviewer or institution has signed this record.

## What Lean proves

The numbering follows [Jiménez, SPA 178 (2024), 104479](https://doi.org/10.1016/j.spa.2024.104479)
and the supplied [version 2 manuscript](https://arxiv.org/abs/2310.05907v2).
The SHA-256 of the supplied LaTeX manuscript is
`a57f9a4e6ad999a558bd918af5ba893968646d4dcec8e620c1571cfddeaf9c9c`.
The [formal statements](WavePLC/Statements.lean) below have the prefix
`WavePLC.SPA.`. The horizon in the notes is finite and positive.
The noise, globally Lipschitz coefficient and deterministic initial data
are as stated in the [README](README.md#theorem-31).

| Case | Lean theorem | Degree of formalization |
| --- | --- | --- |
| Theorem 3.1(a), line | `theorem_3_1a` | Full. One predictable mild solution has every finite stopped moment of order $p\ge2$. A competitor needs the second moment bound. |
| Theorem 3.1(b), plane | `theorem_3_1b` | Full. The solution and uniqueness use the prescribed $0<p<2$ with finite small-jump $p$-moment and drift cancellation for $p<1$. |
| Theorem 3.3, line | `theorem_3_3_one` | Full. A competitor may use another increasing sequence of stopping times escaping to infinity, with a local bound at one $p\ge2$. |
| Theorem 3.3, plane | `theorem_3_3_two` | Full. The alternative stopping times are allowed with the prescribed planar exponent. |

For each fixed $(t,x)$, the exceptional set for equality may depend on
$(t,x)$. The results give no claim of indistinguishability or uniqueness
outside the stated classes. Neither main theorem assumes a positive moment
of the large jumps. The [noise definition](https://github.com/JuanJimenez961/levy-integration-lean/blob/2ec8aeba8576a49f6a1e38d7976465952ac53681/LevyIntegration/Noise.lean)
takes an adapted Poisson random measure whose counts on disjoint future
sets are jointly independent of the past. The [audit](AUDIT.md#the-filtration-in-the-source-manuscript)
explains this interpretation of the preprint.

| Other result | What is checked |
| --- | --- |
| Remark 3.2 | `remark_3_2_one` and `remark_3_2_two` give the restricted solution, its stopped bounds, uniqueness and agreement at each fixed point of the entire backward region. |
| Remark 3.4 | [`remark_3_4_one` and `remark_3_4_two`](WavePLC/SpatialClock.lean) prove comparison conditional on the other mild solution and its bounds. They use the tail moment and spatial cutoff assumptions. Section 2 construction is outside this proof. |
| Lemma 2.1 in the notes | [Both convolution estimates](WavePLC/Cutoff/Convolution.lean) fix the noise before choosing a constant uniform in the domain, input and observation point. The written proof exhibits dependence on $T,N,p,b,\nu$ alone. |
| Lemma A.1 in the notes | [Stopping and removal of stopping](WavePLC/Appendix/Stopping.lean) hold for the given basis and its truncations at a deterministic upper limit. This treats the case of manuscript Lemma A.5 used here. |

[WavePLC](WavePLC.lean) proves the wave equation results. The pinned
[LevyIntegration library](https://github.com/JuanJimenez961/levy-integration-lean/tree/2ec8aeba8576a49f6a1e38d7976465952ac53681)
constructs the stochastic integral for the given noise. The
[Chong theorem](WavePLC/ChongDaniell.lean) proves the predictable version
needed here. The probability space and the Poisson random measure are
inputs. The repository includes [examples with zero jump measure](WavePLC/Examples/Constant.lean).
It does not construct a new probability space carrying nonzero Poisson noise.

## Degree of coverage of the text

| Appendix B.1 | Covered | Partial | Not covered | Distinct Lean theorems cited |
| --- | ---: | ---: | ---: | ---: |
| [Illustrated](PLC.pdf#page=19) | 22 of 25 | 2 | 1 | 44 |

Each count refers to a marked statement or display in [PLC.pdf](PLC.pdf).
These counts give no percentage for the entire journal article.
The [mapping](stamps.yaml) specifies the status and theorem references
for each label. The [claims](claims.yaml) give names and files. The
[paper correspondence](coverage.yaml) records the model as a supplied
input and identifies the special case of Lemma A.5.

**The written proof and the Lean proof may differ.** Lean checks proofs
of formal statements. The comparison with the written statements is a
separate mathematical judgment.

- The written proof uses the Burkholder–Davis–Gundy inequality in
  [(2.25)](PLC.pdf#page=9). This general inequality is the uncovered entry. Lean derives the convolution bound
  using moment estimates, doubling of powers and interpolation.
- The factorial bounds [(3.5)](PLC.pdf#page=12) and
  [(3.14)](PLC.pdf#page=13) have partial coverage. Lean obtains
  finite constants and proves the limit used for uniqueness. The specific
  choices of constants belong to the written proof.
- The proof of the stopping identity uses rounding from above in the
  notes and locality in Lean. Both keep the observation event outside
  the integral.

## Blind review and its limits

**The reviewed text in this release is the illustrated PLC.** During
review there was also an abridged draft. The reports and their original
lists of files retain that history. The draft is excluded from this
release. Every [published review input](review/current.sha256) matches
its counterpart in the applicable records below. The masked mathematical
text of PLC and the Lean library were unchanged across the readings.
The worked examples in [Guide.lean](Guide.lean) were added afterwards
and checked by Lean. They were outside the blind review.

The coordinator prepared [fixed prompts](review/prompts.json) and file
lists before the corresponding readings. Each session started without
the author conversation or prior verdicts. The prompts asked for attempts
to refute the claims. They gave no preferred verdict. The text excerpts
omitted the cover, authorship, diagrams, stamps and verification appendix.
The Lean inputs were source files with identifying credits removed.
The file lists identify what was available to read. They do not show that
every line was inspected.

| Session on 21 December 2026 UTC | Available material | Report |
| --- | --- | --- |
| Stochastic analysis, 00:21 | [Two proof texts](review/probability.sha256) | [Probability review](review/probability.md) |
| Logic and definitions, 00:21 | [186 Lean sources](review/formal.sha256) | [Formal review](review/formal.md) |
| Mathematical correspondence, 00:21 | [Both texts and the Lean sources](review/comparison.sha256) | [Comparison](review/comparison.md) |
| Fresh reading after revision, 00:24 | [Revised texts and the same Lean sources](review/recheck.sha256) | [Recheck](review/recheck.md) |

Times are local run records rounded down to the UTC minute. In the saved
prompts `{packet}` replaces the temporary path. The reviews used separate
contexts of one model. The coordinator knew the author's request,
prepared the files and selected the questions. Access limits were given
as instructions. Recognizable mathematics could still identify the paper.
The process documents the precautions taken. It cannot establish complete
independence from the author or rule out shared model errors.

### Findings and changes

1. The illustrated proof gives the restricted bounds and uniqueness
   in [(3.21)–(3.22)](PLC.pdf#page=15), the approximation in
   [(2.31)](PLC.pdf#page=10) and the simple-test argument after
   [(A.6)](PLC.pdf#page=18). The omissions flagged by readers
   concerned the abridged draft. The scope of Remark 3.4 remains
   conditional in the published proof.
2. The formal reader observed that comparison permits negative horizons
   with empty slabs. Applying this more general theorem at the stipulated
   $T>0$ is valid. The existence theorems explicitly require $T>0$.
3. The source readers left external inputs open. A separate check located
   the predictable modification in [Chong, Lemma 6.2](https://arxiv.org/pdf/1407.8092#page=26),
   dominated convergence in [Chong, Dalang and Humeau, Theorem A.1](https://arxiv.org/pdf/1711.07532#page=32),
   and the competitor's bound in [Jiménez, Theorem 2.5](https://arxiv.org/pdf/2310.05907v2#page=12).
   Checking the statement of Theorem 2.5 leaves its construction outside
   this certificate.

## Evidence and reproduction

The [isolated local snapshot](.lean-receipts/source.commit) has identifier
`e10a3a41424b36c125f28f97d042041a174ba0f6`. It is reproducible without changing
the reader's Git history. The [transcript](.lean-receipts/e10a3a41424b-local-20261221T004627Z-verify.redacted.log)
and [local receipt](.lean-receipts/e10a3a41424b-local-20261221T004627Z.json)
record the build and proof checks.

- Lean 4.36.0 with [Mathlib `fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
  and LevyIntegration `2ec8aeba8576`.
- 69 WavePLC modules, 1,108 WavePLC declarations and 1,253 imported
  LevyIntegration declarations. The axiom audit reported only `propext`,
  `Classical.choice` and `Quot.sound`. The source scan found no proof placeholders.
- The fresh Lean kernel replay passed. Lean, NanoDa and con-leche accepted
  the export rooted at 629 named WavePLC theorems. An inspection of the
  export found type and proof records for every one of the 44 cited theorems.
  The export was byte-identical to the earlier reviewed library export.
  Its SHA-256 is `fab4f38761b5372d85753889ed12c331fdad183ccd53bb4b69a33ad2cc96b1ee`.
- [`lean-pkg` 0.33.0](https://github.com/lean-pkg/lean-pkg/tree/c160a4b878288bfeaa75a2e786ca8f5febc2edae)
  checked the claims, offline coverage records and local build receipt.
  The [audit](AUDIT.md#local-build-receipt) lists the checks outside that scope.

Follow the [environment instructions](README.md#full-protocol-in-appendix-b)
and run from the repository root.

```sh
lake exe cache get
sh scripts/check.sh
lake env leanchecker --fresh --verbose WavePLC
sh scripts/verify-export.sh
shasum -a 256 -c SHA256SUMS
```

The [review check](scripts/check-review.py) reconstructs the masked
illustrated text and all 186 Lean files in the [current list](review/current.sha256).
It compares each with the applicable records. The old entry for
`short.txt` is outside this test. To inspect the masked material, run `python3 scripts/blind-inputs.py DEST` with a new
directory name. The digests check file identity. They do not authenticate
a reviewer, certify a timestamp or guarantee the same verdict on a new run.
