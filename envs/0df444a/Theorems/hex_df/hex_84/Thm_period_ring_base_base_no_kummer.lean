-- Prove2me | Theorems.hex_df.hex_84.Thm_period_ring_base_base_no_kummer
-- name    : period_ring_base.base_no_kummer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:47:10.690963+00:00
-- url     : https://prove2.me/theorems/df844a3b-0454-5fd4-b6c0-b52f3112f1b2
-- title:
--   period ring base: base no kummer
-- statement:
--   The period ring base construction uses the base no kummer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/BasedP.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/BasedP.lean#L16-L27

import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsCoeEqUntiltPFlat
import Definitions.hex_a3.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsBeta
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_44.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTied6
import Definitions.hex_da.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_BasedP
import Theorems.hex_50.hex_50.Thm_Formalism_BasicNotions_CmpTie_Compat_aB
import Theorems.hex_5f.hex_ec.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__B_5120b5ecd0b0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix

theorem period_ring_base.base_no_kummer (l : ℕ) [Fact l.Prime] : ∀ L : Fld l, FiniteDimensional ℚ_[l] L → ∀ x : B l,
    ¬ ∀ σ ∈ L.fixingSubgroup, σB σ x - x = qB l (κ σ) * t l := by sorry
