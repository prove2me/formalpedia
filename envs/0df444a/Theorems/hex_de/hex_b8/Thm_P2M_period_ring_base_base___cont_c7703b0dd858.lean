-- Prove2me | Theorems.hex_de.hex_b8.Thm_P2M_period_ring_base_base___cont_c7703b0dd858
-- name    : P2M_period_ring_base_base___cont_c7703b0dd858
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:47:02.821324+00:00
-- url     : https://prove2.me/theorems/deb836b5-a144-598d-b04e-e059d13cab77
-- title:
--   P2 M period ring base base   cont c7703b0dd858: P2 M period ring base base   cont c7703b0dd858
-- statement:
--   The P2 M period ring base base   cont c7703b0dd858 construction uses the P2 M period ring base base   cont c7703b0dd858 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/BasedP.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/BasedP.lean#L14-L14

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

theorem P2M_period_ring_base_base___cont_c7703b0dd858 (l : ℕ) [Fact l.Prime] : Continuous (κ : GQ l → ℚ_[l]) := by sorry

alias «period_ring_base».«base_κ_cont» := P2M_period_ring_base_base___cont_c7703b0dd858
