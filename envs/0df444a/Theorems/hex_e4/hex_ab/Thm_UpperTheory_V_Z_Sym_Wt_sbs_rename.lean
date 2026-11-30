-- Prove2me | Theorems.hex_e4.hex_ab.Thm_UpperTheory_V_Z_Sym_Wt_sbs_rename
-- name    : UpperTheory.V.Z.Sym.Wt.sbs_rename
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:10:05.400402+00:00
-- url     : https://prove2.me/theorems/e4ab4145-3fdb-52ec-8cdf-6cf9745fdd16
-- title:
--   Wt: sbs rename
-- statement:
--   The Wt construction uses the sbs rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/MemHomogeneousExponentsOneBlock.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/MemHomogeneousExponentsOneBlock.lean#L124-L131

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}
omit [Fintype K]

theorem UpperTheory.V.Z.Sym.Wt.sbs_rename (g : K → GL (Fin d) ℂ) (k : K) (P : MvPolynomial (Unit × Fin d) ℂ) :
    sbs g (rename (inB k) P) = rename (inB k) (sbs (fun _ : Unit => g k) P) := by sorry
