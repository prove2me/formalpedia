-- Prove2me | Theorems.hex_e8.hex_a0.Thm_HarrowThesis_Coherent_eq_3_9
-- name    : HarrowThesis.Coherent.eq_3_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:37:17.333713+00:00
-- url     : https://prove2.me/theorems/e8a05cad-0e52-573b-95c4-89ec6798ef40
-- title:
--   Eq. (3.9) — two cobits are asymptotically equivalent to one qubit plus one ebit: 2[[c → c]] = [q → q] + [q q]
-- statement:
--   With the cobit $[\![c\to c]\!]=\langle\Delta_2\rangle$ (Eq. (3.1), $\Delta_2=\sum_x|x\rangle^A|x\rangle^B\langle x|^{A'}$), the qubit $[q\to q]=\langle\mathrm{id}_2\rangle$ and the ebit $[q\,q]=\langle\Phi_2\rangle$ (Definition 1.18): $2[\![c\to c]\!]\equiv[q\to q]+[q\,q]$, i.e. $2[\![c\to c]\!]\ge[q\to q]+[q\,q]$ and $[q\to q]+[q\,q]\ge2[\![c\to c]\!]$ as asymptotic resource inequalities (Definitions 1.16, 1.23).
--
--   Differences from the source:
--   - reading: "2[[c → c]] = [q → q] + [q q]" (an equality of resources) → ((2 : ℝ) • cobit).Equiv (qubit + ebit), i.e. ≥ in both directions (Definition 1.23); reason: p. 41 equates ≡ with = after Lemma 1.27, and the footnote on p. 80 says the equality "is only asymptotically valid"
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (3.9) (unnumbered, §3.3, PDF 80), p. 80

import Mathlib
import Definitions.hex_a1.hex_c0.Def_HarrowThesis_Coherent_UnitRes

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Coherent

/-- **Eq. (3.9)** (unnumbered, §3.3), Harrow, *Applications of coherent classical communication and
the Schur transform to quantum information theory*, arXiv:quant-ph/0512255v1, p. 80: two cobits are
asymptotically equivalent (Definition 1.23) to one qubit and one ebit,
`2 [[c → c]] = [q → q] + [q q]`, i.e. `2 [[c → c]] ≥ [q → q] + [q q]` and
`[q → q] + [q q] ≥ 2 [[c → c]]`. -/
theorem eq_3_9 : ((2 : ℝ) • cobit).Equiv (qubit + ebit) := by sorry

end HarrowThesis.Coherent
