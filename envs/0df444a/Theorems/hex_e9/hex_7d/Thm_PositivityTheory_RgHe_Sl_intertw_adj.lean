-- Prove2me | Theorems.hex_e9.hex_7d.Thm_PositivityTheory_RgHe_Sl_intertw_adj
-- name    : PositivityTheory.RgHe.Sl.intertw_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:04:52.20483+00:00
-- url     : https://prove2.me/theorems/e97d1dfe-76ff-57ce-be3c-ab54ec82c3cb
-- title:
--   Sl: intertw adj
-- statement:
--   The Sl construction uses the intertw adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/IntertwinerAdjoints/IntertwAdj.lean#L86-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/IntertwinerAdjoints/IntertwAdj.lean#L86-L99

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_a0.hex_da.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f5.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_IntertwinerAdjoints_IntertwAdj
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Sl
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition PI.DSInfCharCap CompanionTheory.D.DSIC Formalism.FourierDecayAlt.P.CapelliAbstractCharacter PositivityTheory.UnitaryDecomposition.Com
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
  {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}

theorem PositivityTheory.RgHe.Sl.intertw_adj {lam : Fin (n + 1) → ℝ} {mu : Fin n → ℝ} (hF : Fits ε ε' e) (hπ : IsDS ε lam π) (hσ : IsDS ε' mu σ)
    (i : H' →L[ℂ] H) (hn : ∀ x, ‖i x‖ = ‖x‖) (hi : IsHMap ε' e π σ i) :
    Intertw ε' e π σ (ContinuousLinearMap.adjoint i) := by sorry
