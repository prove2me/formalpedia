-- Prove2me | Theorems.hex_f9.hex_4b.Thm_Sawin2026_V4_log_gram_le_padicPlace_uncond
-- name    : Sawin2026.V4.log_gram_le_padicPlace_uncond
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T16:42:07.14696+00:00
-- url     : https://prove2.me/theorems/f94b47dc-e94a-5741-992d-20c6c0e1eb2e
-- title:
--   Covolume inequality at GRHLean's p-adic places, without assuming places exist
-- statement:
--   Let $B\in\mathbb Z^{n\times d}$ be a saturated basis and $A\in\mathbb Q^{n\times n}$ with $\det A\ne0$. Put $y=AB$ and $G(M)=\det(MM^{\mathsf T})$. Let $e:\mathbb N\to\mathbb R$ and $\delta\in\mathbb R$ satisfy $\sum_{\ell\in U}e(\ell)\le\delta$ for every finite $U$. Suppose that for every prime $\ell$ and every GRHLean PadicPlace $\iota_\ell:\mathbb C\to\mathbb C_\ell$ there is $u\in\mathbb C^{n\times n}$ with $e^{-e(\ell)}\le\|\iota_\ell(\det u)\|$ and every entry of $\iota_\ell(uy)$ of norm at most $1$. Then
--   $$\log G(B)\;\le\;\log G(y)+2\delta.$$
--   This is the earlier place-measured covolume inequality (Sawin2026.V4.log_gram_le_padicPlace) with the hypothesis that each prime has a place removed, since every prime has one. It links the rational covolume form of Sawin's reformulation to GRHLean's IndexLe certificates. It does not match IndexLe's integrality condition or its covolume, and it is not Theorem C.
-- source:
--   K. Pratt, GRH from A, B, C (note, Dec 2026), Section 4, Theorem 4.1 (C); W. Sawin, replies on the GRH Polymath Zulip (Dec 2026); GRHLean.Data.IndexLe and GRHLean.PadicPlace (platform definitions GRHLeanT372, GRHLeanT016). The place-existence step is the classical isomorphism C ≅ C_p (Steinitz).

import Definitions.hex_ed.hex_db.Def_Sawin2026_Defs
import Definitions.hex_70.hex_af.Def_GRHLeanT016
open Matrix
-- GRHLean (Def_GRHLeanT000) makes Classical.decEq a global instance; undo it here.
attribute [-instance] Classical.decEq Classical.propDecidable

namespace Sawin2026.V4

theorem log_gram_le_padicPlace_uncond {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (e : ℕ → ℝ) (δ : ℝ)
    (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (hloc : ∀ l [Fact l.Prime] (ι : GRHLean.PadicPlace l), ∃ u : Matrix (Fin n) (Fin n) ℂ,
      Real.exp (-e l) ≤ ‖ι.ιₚ u.det‖ ∧
      ∀ i j, ‖ι.ιₚ ((u * (A * B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ)) i j)‖ ≤ 1) :
    Real.log (gram (B.map (Int.cast : ℤ → ℚ))) ≤
      Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * δ := by sorry

end Sawin2026.V4
