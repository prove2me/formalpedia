-- Prove2me | Theorems.hex_f2.hex_b2.Thm_GlobalTheory_VolOnto_homLat_le_span
-- name    : GlobalTheory.VolOnto.homLat_le_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:04.187922+00:00
-- url     : https://prove2.me/theorems/f2b269b6-0617-59fd-95a1-8d1d617ce589
-- title:
--   Vol Onto: hom Lat le span
-- statement:
--   The Vol Onto construction uses the hom Lat le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixHomLatticeLeSpanIdealHomImage.lean#L228-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixHomLatticeLeSpanIdealHomImage.lean#L228-L325

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixHomLatticeLeSpanIdealHomImage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
variable {O E W Qq : Type} [CommRing O] [IsDedekindDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq]

theorem GlobalTheory.VolOnto.homLat_le_span (P : HeightOneSpectrum O) {p : ℕ} (ρ : E →+* Qq) (hp : Irreducible (p : W))
    (h1 : ∀ x : O, ∃ y : W, ρ (algebraMap O E x) = algebraMap W Qq y ∧ (x ∈ P.asIdeal ↔ (p : W) ∣ y))
    {k k' : ℕ} (N : Submodule O (Fin k → E)) (N' : Submodule O (Fin k' → E)) (hN : N.FG)
    (a : Matrix (Fin k) (Fin k) Qq) (ha : IsUnit a.det)
    (hNa : Submodule.span W ((fun x i => ρ (x i)) '' (N : Set (Fin k → E))) = colSpan W a)
    (Y : Set (Matrix (Fin k') (Fin k) E))
    (hY : ∀ A : Matrix (Fin k') (Fin k) E, (∀ n ∈ N, A *ᵥ n ∈ N') →
      ∃ t : O, t ∉ P.asIdeal ∧ algebraMap O E t • A ∈ Y) :
    homLat W (colSpan W a) (Submodule.span W ((fun x i => ρ (x i)) '' (N' : Set (Fin k' → E)))) ≤
      Submodule.span W ((fun A : Matrix (Fin k') (Fin k) E => A.map ρ) '' Y) := by sorry
