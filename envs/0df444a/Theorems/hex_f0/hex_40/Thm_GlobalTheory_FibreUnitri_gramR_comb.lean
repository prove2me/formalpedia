-- Prove2me | Theorems.hex_f0.hex_40.Thm_GlobalTheory_FibreUnitri_gramR_comb
-- name    : GlobalTheory.FibreUnitri.gramR_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:56:21.91329+00:00
-- url     : https://prove2.me/theorems/f0405990-01a7-5684-ae81-7ea10ec7644d
-- title:
--   Fibre Unitri: gram R comb
-- statement:
--   The Fibre Unitri construction uses the gram R comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramMapFibreMeasureUnitriangularInvariant.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramMapFibreMeasureUnitriangularInvariant.lean#L22-L33

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreFamilyUnique
import Definitions.hex_74.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularColumnOpsPreserveHaarTuplesHermitiaStatement
import Definitions.hex_fe.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureUnitriangularInvariant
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
open GlobalTheory GlobalTheory.FibreUnitri
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E)

theorem GlobalTheory.FibreUnitri.gramR_comb {M a : ℕ} (J : Matrix (Fin M) (Fin M) E) (u : Matrix (Fin a) (Fin a) (R ⊗[F] E))
    (X : Fin a → Fin M → R ⊗[F] E) :
    gramR R σ J (fun b => ∑ c, u c b • X c) = (u.map (sigR R σ)).transpose * gramR R σ J X * u := by sorry
