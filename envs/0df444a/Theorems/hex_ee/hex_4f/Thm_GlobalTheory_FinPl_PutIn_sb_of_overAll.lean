-- Prove2me | Theorems.hex_ee.hex_4f.Thm_GlobalTheory_FinPl_PutIn_sb_of_overAll
-- name    : GlobalTheory.FinPl.PutIn.sb_of_overAll
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:11:14.962824+00:00
-- url     : https://prove2.me/theorems/ee4f480a-16fb-5ad4-b3c4-4821443f61a1
-- title:
--   Put In: sb of over All
-- statement:
--   The Put In construction uses the sb of over All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PutInSplitPlacesDatumProductOnHalf.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PutInSplitPlacesDatumProductOnHalf.lean#L25-L36

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrOfMulEqZero
import Definitions.hex_0e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfTensorOrthogonalIdempotentsStatement
import Definitions.hex_10.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelCompIdempotentSplitTensorStatement
import Definitions.hex_e8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceModelRestrictedTensorFixedHalfStatement
import Definitions.hex_71.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DatumListConsEqIdempotentTensorStatement
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointIdempotentsOrthogonalSumPlacesStatement
import Definitions.hex_11.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PutInSplitPlacesDatumProductOnHalf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PutIn
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem GlobalTheory.FinPl.PutIn.sb_of_overAll (ψ : AddChar (AF D.host.F) ℂ) {p : ι → SplitPt D k} {S T : HSp D} (α : ∀ i, Frame (p i) S n')
    (β : ∀ i, Frame (p i) T n) (LS : Lat S) (LT : Lat T) (Ψ : ι → Matrix n n' k → ℂ) (f : WO S T → ℂ) :
    ∀ (J : List ι) (f' : WO S T → ℂ), OverAll ψ α β LS LT Ψ J f f' → ∀ i ∈ J, Ψ i ∈ SB (Matrix n n' k) := by sorry
