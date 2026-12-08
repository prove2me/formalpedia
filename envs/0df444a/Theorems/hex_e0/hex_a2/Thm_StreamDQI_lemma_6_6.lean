-- Prove2me | Theorems.hex_e0.hex_a2.Thm_StreamDQI_lemma_6_6
-- name    : StreamDQI.lemma_6_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:51.695744+00:00
-- url     : https://prove2.me/theorems/e0a2d868-1141-5eb9-9c47-35598f06e531
-- title:
--   Lemma 6.6 (p. 28): density-restoring refinement: E[codim] = O(h²|Π|) with a constant independent of k
-- statement:
--   There is an absolute $C>0$ such that for every $\gamma\in(0,1)$, every number $k$ of parties and every deterministic $k$-party blackboard protocol $\Pi$ on uniform independent input bits, there is a protocol $\Pi'$ with the same output on every input, whose leaf rectangles lie inside the leaf rectangles of $\Pi$ reached by the same inputs, whose complete-message nodes are all $\gamma$-subcube-like, and whose random leaf $R$ satisfies $\mathbb E[\mathrm{codim}(R)]\le C|\Pi|/(1-\gamma)$; at $\gamma=1-h^{-2}$ this is $\mathbb E[\mathrm{codim}(R)]=O(h^2|\Pi|)$ (6.8), with a constant independent of the number of parties.
--
--   Differences from the source:
--   - generalization: γ = 1 − h^{−2}, E[codim(R)] = O(h²|Π|) → every γ ∈ (0,1), E[codim(R)] ≤ C|Π|/(1 − γ) with absolute C; reason: the proof gives E[codim(R)] ≤ (1 + log e)|Π|/(1 − γ) for any γ (p. 29); 1/(1 − γ) = h² at γ = 1 − h^{−2}
--   - encoding: a γ-subcube-like refinement with the same output → Π′ has Π's output on every input and each leaf rectangle of Π′ is contained in the leaf rectangle of Π for the same input; subcube-likeness is with respect to the fixed coordinates of each factor; reason: refinement means Π's transcript is determined by Π′'s; for γ > 0 the sets I_a of Definition 6.4 are exactly the fixed coordinates
-- source:
--   arXiv:2610.01902v2, Lemma 6.6, p. 28

import Mathlib
import Definitions.hex_f4.hex_67.Def_StreamDQI_Protocols

set_option autoImplicit false

namespace StreamDQI

/-- **Lemma 6.6** (arXiv:2610.01902v2, p. 28). Every deterministic `k`-party blackboard protocol
`Π` on uniform independent input bits has a `γ`-subcube-like refinement `Π'` with the same
output whose random leaf `R` satisfies `E[codim(R)] = O(h²|Π|)` for `γ = 1 − h^{−2}`, with an
implicit constant independent of the number of parties. Stated for every `γ ∈ (0, 1)` with the
bound `C |Π|/(1 − γ)` (which is `C h² |Π|` at `γ = 1 − h^{−2}`): `Π'` has the output of `Π` on every
input, each leaf rectangle of `Π'` lies inside the leaf rectangle of `Π` reached by the same
input, every complete-message node of `Π'` is `γ`-subcube-like (with respect to its fixed
coordinates), and the expected codimension of the leaf of `Π'` on a uniform input is at most
`C |Π|/(1 − γ)`. -/
theorem lemma_6_6 : ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∀ (k : ℕ) (Nsz : Fin k → ℕ) {O : Type} (Pi : BProt k (fun a => Fin (Nsz a) → Bool) O),
      ∃ Pi' : MProt k (fun a => Fin (Nsz a) → Bool) O,
        (∀ x, Pi'.run x = Pi.run x) ∧
        (∀ x a, Pi'.leafRect (fun _ => Set.univ) x a ⊆ Pi.leafRect (fun _ => Set.univ) x a) ∧
        (∀ x, ∀ R ∈ Pi'.pathRects (fun _ => Set.univ) x, ∀ a,
          IsSubcubeLike γ (R a) (fixedCoords (R a))) ∧
        (∑ x : (∀ a, Fin (Nsz a) → Bool), (codim (Pi'.leafRect (fun _ => Set.univ) x) : ℝ)) /
            (Fintype.card (∀ a, Fin (Nsz a) → Bool) : ℝ) ≤ C * (Pi.depth : ℝ) / (1 - γ) := by sorry

end StreamDQI
