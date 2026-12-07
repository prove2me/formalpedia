-- Prove2me | Theorems.hex_db.hex_fe.Thm_GlobalTheory_LocalStabiliserTie_exists_tied_haar
-- name    : GlobalTheory.LocalStabiliserTie.exists_tied_haar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:46.783516+00:00
-- url     : https://prove2.me/theorems/dbfe4548-1ff4-5aee-ad3a-9c44eeec7e4a
-- title:
--   Local Stabiliser Tie: exists tied haar
-- statement:
--   The Local Stabiliser Tie construction uses the exists tied haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameStabilizerHaarNormalisedFibreMeasure.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameStabilizerHaarNormalisedFibreMeasure.lean#L17-L45

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
import Definitions.hex_03.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSelfDualMeasuresFibreFamilyExistStatement
import Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarFrameStabilizerLocalFixerSectionProductStatement
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarFrameStabiliserCompatibleFibreStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimilitudeConjPreservesUnitaryHaarAtFinitePlaceStatement
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
import Definitions.hex_9d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiVNeOneOfTrace
import Definitions.hex_72.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualTrace
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameStabilizerHaarNormalisedFibreMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.LocalStabiliserTie

theorem GlobalTheory.LocalStabiliserTie.exists_tied_haar : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → Formalism.MainNotions.UnusedSlot34.SWa1 F E σ n J → Formalism.L2.SG.Pf.NcWeil.StabilizerFirstChernCompatibility F E σ n J → ∀ (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → Formalism.L2.SG.LocVol.IsStdChar ψ → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → 2 * (r + 1) < n → ∀ μG : Measure (HA (Fv F v) σ J), μG.IsHaarMeasure → ∃ μS : Measure (Ssub (Fv F v) σ J P), μS.IsHaarMeasure ∧ Formalism.L2.SG.LocVol.LocTieW σ J ψ v P μG μS := by sorry
