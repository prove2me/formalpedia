-- Prove2me | Theorems.hex_e8.hex_94.Thm_GlobalTheory_CompanionTheory_SW_SwEmpty_fibre_zero_of_one
-- name    : GlobalTheory.CompanionTheory.SW.SwEmpty.fibre_zero_of_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:09:23.768484+00:00
-- url     : https://prove2.me/theorems/e89471c1-13d0-5597-8dc3-dc660cd139fd
-- title:
--   Sw Empty: fibre zero of one
-- statement:
--   The Sw Empty construction uses the fibre zero of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SiegelWeilMeasureAddBlockAnisotropic.lean#L27-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SiegelWeilMeasureAddBlockAnisotropic.lean#L27-L68

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_5a.hex_96.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_BlockOneDetHermitianGram
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_d1.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureRankOneStatement
import Definitions.hex_15.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZeroStatement
import Definitions.hex_8d.hex_b2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsGramFiberMeasuresStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_0e.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductLocalDensitiesConvergesStatement
import Definitions.hex_e2.hex_77.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddBlockAnisotropic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SwEmpty
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SW.SwEmpty.fibre_zero_of_one (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (R : Type) [CommRing R] [Algebra F R]
    [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R] (hLoc : IsLocR R)
    {d : ℕ} (b : Module.Basis (Fin d) F E) (lam : Measure R) (hlam : lam.IsAddHaarMeasure)
    (t : F) (ht : t ≠ 0) {n : ℕ} (T : Matrix (Fin n) (Fin n) E)
    (hT' : ∀ a b, σ (blockOne (algebraMap F E t) T b a) = blockOne (algebraMap F E t) T a b)
    (T1 : Matrix (Fin 1) (Fin 1) E) (hT1e : T1 = fun _ _ => algebraMap F E t)
    (hT1 : ∀ a b, σ (T1 b a) = T1 a b)
    (m1 : HermR R σ 1 → Measure (Fin 1 → Fin M → R ⊗[F] E))
    (m : HermR R σ (n + 1) → Measure (Fin (n + 1) → Fin M → R ⊗[F] E))
    (hm1 : IsGramFib R σ J 1 (coordW R b lam 1 M) (coordHerm R σ b lam 1) m1)
    (hm : IsGramFib R σ J (n + 1) (coordW R b lam (n + 1) M) (coordHerm R σ b lam (n + 1)) m)
    (h0 : m1 (hermOf R σ T1 hT1) = 0) :
    m (hermOf R σ (blockOne (algebraMap F E t) T) hT') = 0 := by sorry
