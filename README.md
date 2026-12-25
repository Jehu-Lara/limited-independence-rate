# How fast limited independence approaches the correlation gap e/(e-1)

[![check](https://github.com/Jehu-Lara/limited-independence-rate/actions/workflows/check.yml/badge.svg)](https://github.com/Jehu-Lara/limited-independence-rate/actions/workflows/check.yml)

Lean files and checking programs for the paper

> Reperta Laboratory and Jehu Lara, *How fast limited independence approaches the correlation gap e/(e-1)*, version 2.5, 25 December 2026 ([PDF](paper/Reperta-Mathematics-09-v2.5.pdf)).

**No person has checked the proofs.** The statements, proofs, programs and text were produced by AI systems under the direction of Jehu Lara.

Version 2.5 changes no main theorem. It corrects errors of detail that another AI system (GPT-6.3 Astra) found in version 2.4, says for which n the reduction in Theorem 3 is exact, and adds references.

## Lean files

| File | Theorem | Content |
|---|---|---|
| `Velocidad.lean` | `cubre` | inequality (1) |
| | `etapa` | Lemma 6, from a fixed starting set |
| | `par`, `cabe`, `compensa` | identity (5), the marginal inequality, the cancellation in Lemma 5 |
| | `cuadrado` | the completed square in Lemma 7 |
| `Copias.lean` | `identidad` | identity (15) for every order |
| | `holgura` | the pointwise inequality behind `σ ≥ 0` |
| | `fila_alta`, `fila_cero` | the lower bounds for `g` in Step 4 |
| | `positiva` | the last step of Lemma 13 |

The three main theorems are not formalized as a whole. Section 11 of the paper lists what has only a written proof. `check/oblivious.py` computes the optimal size laws of Section 8 for growing `n`, and `check/small.py` checks the smallest case with an independent linear program. `check/sizes_t2.py` checks the remark on optimal sizes for `t = 2` with exact fractions.

All files were checked with Lean 4.27.0, and those that import Mathlib with Mathlib v4.27.0. They contain no `sorry` and no `native_decide`, and use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The files in `lean/altered` contain a deliberate error, and Lean must reject them.

The folder is a Lake project. Run `lake build`. After that, `python check/axioms.py` lists the axioms, and `python check/altered.py` runs Lean on the altered files.

## Use of artificial intelligence

The mathematics, the proofs, the programs and the text were produced by AI systems under the direction of Jehu Lara, as stated in the paper. No person has checked the proofs line by line.

## License

Apache License 2.0, see `LICENSE`.
