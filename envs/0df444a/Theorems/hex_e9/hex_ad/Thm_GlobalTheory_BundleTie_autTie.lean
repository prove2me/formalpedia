-- Prove2me | Theorems.hex_e9.hex_ad.Thm_GlobalTheory_BundleTie_autTie
-- name    : GlobalTheory.BundleTie.autTie
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:43:33.285058+00:00
-- url     : https://prove2.me/theorems/e9ad3833-8508-56ff-bdfd-c9e378273bb3
-- title:
--   Bundle Tie: aut Tie
-- statement:
--   The Bundle Tie construction uses the aut Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/Chi2ApplyOne.lean#L73-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/Chi2ApplyOne.lean#L73-L93

import Mathlib
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_88.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DEqFinrankHHX
import Definitions.hex_3a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FEqAndRdEq
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeRatioEqSignatureIndex
import Definitions.hex_f5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolFormalDegreeEq
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Chi2ApplyOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory GlobalTheory.BundleTie
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.BundleTie.autTie : ∀ (D : D7) (X : HidaSetting D), Nonempty (D.s.HH ≃ₗᵢ[ℂ] HHX X) →
    Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I) → D.what₂.Dstar = Formalism.MainNotions.StandardLattice.DstarD D →
    X.B.I = Formalism.L2.SG.InstExistsPf.instOf D → Formalism.MainNotions.StandardLattice.VolTie D → cdScaleTie D → dsigTie D →
    AutTie D X.B X.pl := by sorry
