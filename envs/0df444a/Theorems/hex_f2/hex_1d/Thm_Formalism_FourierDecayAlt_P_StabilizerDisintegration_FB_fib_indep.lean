-- Prove2me | Theorems.hex_f2.hex_1d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_FB_fib_indep
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB.fib_indep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:25:45.530132+00:00
-- url     : https://prove2.me/theorems/f21d0ec6-2351-5999-acc7-07fbde6c716d
-- title:
--   FB: fib indep
-- statement:
--   The FB construction uses the fib indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentCharacterOneOfProduct.lean#L152-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentCharacterOneOfProduct.lean#L152-L229

import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_7f.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCharacterOneOfProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable (S : B.RealPlaceData k r Wp Wq)

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB.fib_indep (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (hbase : D.IsBaseFrame S ν' m₀) (pt : C.LPt)
    (hp : D.IsLocPt pt (r + 1)) (hG : 0 < D.ptG (Tz k r S.z * Tz k r S.z') r pt) {σ : B.Mat k r}
    (hE : m₀ * σ ∈ B.GV k r ∧ Zhat k r S.z S.z' (m₀ * σ) = D.ptMatN pt (r + 1) ∧
      D.IsDFrame S ν' m₀ (m₀ * σ) ∧ σ ∈ UH (Hpk k r) ∧
      (∀ x, inWb k r x → herm (Hpk k r) x S.z' = 0 → herm (Hpk k r) x ν' = 0 → σ *ᵥ x = x) ∧
      (∀ g ∈ UH (Hpk k r), (∀ a : Fin r, g *ᵥ Dx2.DF.ee k r a = Dx2.DF.ee k r a ∧
        g *ᵥ Dx2.DF.es k r a = Dx2.DF.es k r a) → g *ᵥ S.z' = S.z' → g *ᵥ ν' = ν' → σ * g = g * σ))
    {μ0 μ0' : Measure (Mt k r)} (hμ0 : B.IsHaarOn (C2.N0set k r S.z) μ0)
    (hμ0' : B.IsHaarOn (C2.N0set k r S.z') μ0') (F : B.Mat k r → (Wq →L[ℂ] Wp))
    {v u' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hv : v ∈ C2.UTset (r + 1)) (hu' : u' ∈ C2.UTset (r + 1))
    {g2 : B.Mat k r} (hg2 : g2 ∈ B.GV k r)
    (hZ2 : Zhat k r S.z S.z' g2 = Zhat k r S.z S.z' ((C2.tauM k r S.z v)⁻¹ * (m₀ * σ) * C2.tauM k r S.z' u'))
    (hD2 : D.IsDFrame S ν' m₀ g2) :
    PBI.fibInt S μ0 μ0' F g2 = PBI.fibInt S μ0 μ0' F ((C2.tauM k r S.z v)⁻¹ * (m₀ * σ) * C2.tauM k r S.z' u') := by sorry
