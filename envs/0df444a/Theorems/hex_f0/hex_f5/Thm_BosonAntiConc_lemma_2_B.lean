-- Prove2me | Theorems.hex_f0.hex_f5.Thm_BosonAntiConc_lemma_2_B
-- name    : BosonAntiConc.lemma_2_B
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:12.433585+00:00
-- url     : https://prove2.me/theorems/f0f54c12-61ff-5dac-b071-6b980485a781
-- title:
--   Lemma 2 (Appendix B) — $L$, $R$, $H=[L,R]$ satisfy the $\mathfrak{sl}_2$ relations (corrected: $\pi(e)=R$, $\pi(f)=-L$)
-- statement:
--   On the operator space $\mathcal W=\bigoplus_n W_n$, the lowering map $L(X)=\sum_s a_sXa_s^\dagger$, the raising map $R(X)=\sum_s a_s^\dagger Xa_s$ and their commutator $H=[L,R]$ satisfy the $\mathfrak{sl}_2$ commutation relations
--   $$[H,R]=2R,\qquad [H,L]=-2L,\qquad [L,R]=H .$$
--   In particular $\mathfrak{sl}_2(\mathbb C)$ acts on $\mathcal W$ through the Lie algebra representation $\pi:\mathfrak{sl}_2\to\mathrm{End}(\mathcal W)$ with
--   $$\pi(e)=R,\qquad \pi(f)=-L,\qquad \pi(h)=H,$$
--   where $e,f,h$ is the canonical basis of traceless $2\times2$ matrices, $[h,e]=2e$, $[h,f]=-2f$, $[e,f]=h$.
--
--   This is the $\mathfrak{sl}_2$ half of the Howe duality on $\mathcal W$.
--
--   **Formalization Note** Brackets in $\mathrm{End}(\mathcal W)$ are commutators $AB-BA$; a representation of $\mathfrak{sl}_2$ is a linear map $\pi$ with $\pi[x,y]=\pi(x)\pi(y)-\pi(y)\pi(x)$.
--
--   Differences from the source:
--   - correction: π(e) = E, π(f) = −F (Eq. (B17)) → π(e) = R, π(f) = −L; reason: notation slip: E, F are the arrows of Fig. 1; the main text Eq. (19) and the proof's conclusion (B52) write π(e) = R, π(f) = −L
--   - generalization: m ≥ 1 modes (implicit) → every m ∈ ℕ, including the degenerate m = 0; reason: all objects are trivial at m = 0; for m ≥ 1 the statement is the source's
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Appendix B, Lemma 2, p. 18 (Eqs. (B14)–(B18))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Lemma 2 (Appendix B)** (arXiv:2604.14323v1, Lemma 2, p. 18). The lowering map `L`, the
raising map `R` and their commutator `H = [L, R]` on the operator space `𝒲 = ⊕ₙ Wₙ` satisfy the
`𝔰𝔩₂` commutation relations `[H, R] = 2R`, `[H, L] = −2L`, `[L, R] = H`, and `𝔰𝔩₂(ℂ)` acts on
`𝒲` through the Lie algebra representation `π` with `π(e) = R`, `π(f) = −L`, `π(h) = H`, where
`e, f, h` is the canonical basis of traceless `2 × 2` matrices (Eq. (B18)). Brackets in `End(𝒲)` are commutators `[A, B] = AB − BA`; a representation of
`𝔰𝔩₂` is a linear map `π` with `π[x, y] = [π x, π y]`. -/
theorem lemma_2_B (m : ℕ) :
    Hop m * Rop m - Rop m * Hop m = (2 : ℂ) • Rop m ∧
      Hop m * Lop m - Lop m * Hop m = -((2 : ℂ) • Lop m) ∧
      Lop m * Rop m - Rop m * Lop m = Hop m ∧
      ∃ π : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] Module.End ℂ (OpSpace m),
        (∀ x y, π ⁅x, y⁆ = π x * π y - π y * π x) ∧
        π sl2e = Rop m ∧ π sl2f = -Lop m ∧ π sl2h = Hop m := by sorry

end BosonAntiConc
