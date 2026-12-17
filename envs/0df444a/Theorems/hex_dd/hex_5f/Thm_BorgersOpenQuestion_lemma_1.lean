-- Prove2me | Theorems.hex_dd.hex_5f.Thm_BorgersOpenQuestion_lemma_1
-- name    : BorgersOpenQuestion.lemma_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:04:51.144485+00:00
-- url     : https://prove2.me/theorems/dd5fa491-a146-5cdc-9a7a-9b9841270350
-- title:
--   Lemma 1 — UD-implementation forces g[×_i S^z_i] = {z}
-- statement:
--   In a cardinal implementation problem $[\Theta,\Omega,f:\Theta\to Z]$ (finite agents $I$ with $|I|\ge2$, finite outcomes $Z$ with $|Z|\ge2$; $\Theta\subseteq\Theta^*$, $\Omega\subseteq\bigcup_{\theta\in\Theta}\Omega^{[\theta,\mathbb R]}$, $\Omega_\theta\ne\emptyset$ for every $\theta\in\Theta$) such that $f$ is surjective and $\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}}\subseteq\Theta\subseteq\Theta^{\mathrm{strict}}$, if $f$ is UD-implemented by a stochastic mechanism $M=\langle S,g\rangle$ with finite strategy sets, then $g[\times_{i\in I}S^z_i]=\{z\}$ for every $z\in Z$.
--
--   Differences from the source:
--   - encoding: SCF f : Θ → Z; f surjective → total f : (I → Z → Z → Prop) → Z used only on Θ; Set.SurjOn f Θ univ; reason: Lean convention; values of f off Θ never enter any definition, so every SCF on Θ is covered exactly
--   - encoding: stochastic mechanism with finite strategy sets S_i (footnote 1) → strategy types S : I → Type u with ∀ i, Finite (S i), u an arbitrary universe; reason: Lean convention; every finite strategy set is in bijection with such a type, and implementability is invariant under relabelling strategies
--   - encoding: opponent profiles s_{-i} ∈ S_{-i} → full profiles s with the i-th coordinate overwritten by Function.update; reason: Lean convention; the overwritten coordinate is irrelevant, so the same opponent profiles are quantified
--   - encoding: lotteries Δ(Z), outcome z identified with the degenerate lottery → points of stdSimplex ℝ Z; z ↦ dirac z = Pi.single z 1; reason: Lean convention; same probability vectors and same expected utilities
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Lemma 1, p. 8

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u

namespace BorgersOpenQuestion

/-- **Lemma 1** (Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Lemma 1, p. 8). In a cardinal implementation problem
`[Θ, Ω, f : Θ → Z]` such that `f` is surjective and `Θuna ∩ Θstrict ⊆ Θ ⊆ Θstrict`, if `f` is
UD-implemented by a (finite-action) stochastic mechanism `M = ⟨S, g⟩`, then
`g[×_{i∈I} S^z_i] = {z}` for every `z ∈ Z`.

**Formalization Note.**
* Standing assumptions (p. 4): `I`, `Z` finite (`Fintype`), `|I| ≥ 2`, `|Z| ≥ 2`.
* A cardinal implementation problem `[Θ, Ω, f]` is `IsCardinalProblem Θ Ω` with `f` a total
  function whose values off `Θ` are never used; "`f` surjective" is `Set.SurjOn f Θ univ`.
* "A stochastic mechanism" in Sections 2–5 has finite strategy sets (footnote 1, p. 5): strategy
  types `S : I → Type u` with `∀ i, Finite (S i)`, in an arbitrary universe `u`.
* `g[×_i S^z_i]` is the image under `g` of the product set `Set.pi univ (fun i => Sz g i z)`, and
  `{z}` is the singleton of the degenerate lottery `dirac z`; the equality includes that the
  product is nonempty. -/
theorem lemma_1 {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    (hdomLower : unaDomain I Z ∩ strictDomain I Z ⊆ Θ) (hdomUpper : Θ ⊆ strictDomain I Z)
    {S : I → Type u} (hS : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z)
    (himpl : UDImplements Θ Ω f g) :
    ∀ z : Z, g '' Set.pi Set.univ (fun i => Sz g i z) = {dirac z} := by sorry

end BorgersOpenQuestion
