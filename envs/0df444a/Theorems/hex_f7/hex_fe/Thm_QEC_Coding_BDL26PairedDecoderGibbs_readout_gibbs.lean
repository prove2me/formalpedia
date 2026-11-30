-- Prove2me | Theorems.hex_f7.hex_fe.Thm_QEC_Coding_BDL26PairedDecoderGibbs_readout_gibbs
-- name    : QEC.Coding.BDL26PairedDecoderGibbs.readout_gibbs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T20:10:32.314734+00:00
-- url     : https://prove2.me/theorems/f7fe56df-8756-41a9-9d33-ed9ce80c2dc1
-- title:
--   BDL26 Paired Decoder Gibbs: readout gibbs
-- statement:
--   Exact physical Gibbs readout through the unchanged complete channel.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderGibbs.lean#L563-L570
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderGibbs.lean#L563-L570

import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_c7.hex_97.Def_QEC_Coding_CSS_GibbsSyndrome_Translation
import Definitions.hex_e0.hex_d5.Def_QEC_Semantics_Dynamics_Davies_FrequencyLocality
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderGibbs
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26PairedDecoderChannel
open scoped BigOperators TensorProduct
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderGibbs._p2m_local_instance_0acfdf3e5b_23
attribute [local instance] QEC.Coding.BDL26PairedDecoderGibbs._p2m_local_instance_0acfdf3e5b_24
attribute [local instance] QEC.Coding.BDL26PairedDecoderGibbs._p2m_local_instance_0acfdf3e5b_416

theorem QEC.Coding.BDL26PairedDecoderGibbs.readout_gibbs (beta : ℝ) :
    readout S n (gibbs S (n+2) beta).toOperator = ThermalEncoding.PauliLikePair.maximallyMixedQubit.toOperator := by sorry
