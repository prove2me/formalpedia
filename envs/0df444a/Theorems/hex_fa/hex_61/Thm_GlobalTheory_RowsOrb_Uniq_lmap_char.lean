-- Prove2me | Theorems.hex_fa.hex_61.Thm_GlobalTheory_RowsOrb_Uniq_lmap_char
-- name    : GlobalTheory.RowsOrb.Uniq.lmap_char
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:59:14.62937+00:00
-- url     : https://prove2.me/theorems/fa61495e-297f-5e0e-b9f7-954e209294b6
-- title:
--   Uniq: lmap char
-- statement:
--   The Uniq construction uses the lmap char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L257-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsEqOfStabilizerConjugateLattices.lean#L257-L305

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {D : D7}

theorem GlobalTheory.RowsOrb.Uniq.lmap_char (X : HidaSetting D) (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (aa aa' : Fin D.R.rS → FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E)
    {f : Fin D.R.rS → (VS D).V} {L : Submodule (𝓞 D.host.E) (VS D).V}
    (hd : ∀ a b, (VS D).hT (X.eX a) (f b) = if a = b then 1 else 0)
    (hL : ∀ x ∈ L, ∀ a, (VS D).hT (X.eX a) x = 0 ∧ (VS D).hT (f a) x = 0)
    (hΛ : Λ = Formalism.L2.SG.Saturated.latSpan aa X.eX ⊔ L ⊔ Formalism.L2.SG.Saturated.latSpan aa' f)
    (w : GlobalTheory.RowsOrb.Wb X) :
    w ∈ GlobalTheory.RowsOrb.Lmap X u Λ ↔ ∃ l ∈ L, P (VS D).hT X.eX X.fY l = (w : (VS D).V) := by sorry
