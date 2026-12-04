-- Prove2me | Theorems.hex_f3.hex_9d.Thm_Formalism_L2_SG_Pf_CarrierBase_baseFromX_of
-- name    : Formalism.L2.SG.Pf.CarrierBase.baseFromX_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:27:28.885239+00:00
-- url     : https://prove2.me/theorems/f39d92c6-0efa-5049-9323-812d5ea53945
-- title:
--   Carrier Base: base From X of
-- statement:
--   The Carrier Base construction uses the base From X of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L290-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L290-L307

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierBase
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F)
  {g : ℝ} {k r : ℕ} {Qm : Matrix (Fin X.B.I.n) (Fin (2 * r + k + 1)) ℂ}
  {Qim : Matrix (Fin (2 * r + k + 1)) (Fin X.B.I.n) ℂ}

theorem Formalism.L2.SG.Pf.CarrierBase.baseFromX_of [IsCMField D.host.E] {Wp Wq : InfinitePlace D.host.E → Type}
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    (S : Formalism.FourierDecayAlt.C.HidaSetting D.host.E Wp Wq) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k)
    (τ : Fin S.f ≃ InfinitePlace X.B.I.F)
    (Q : ∀ _ : InfinitePlace X.B.I.F, Matrix (Fin X.B.I.n) (Fin (2 * S.G.r + S.G.k + 1)) ℂ)
    (Qi : ∀ _ : InfinitePlace X.B.I.F, Matrix (Fin (2 * S.G.r + S.G.k + 1)) (Fin X.B.I.n) ℂ)
    (hQ : ∀ v, Q v * Qi v = 1) (hi : ∀ v, i0 v = i0' v) :
    BaseFromX X S u u' i0 i0' τ Q Qi (fun j => Qi (τ j) *ᵥ X.wfr u' (τ j) (i0' (τ j)))
      (fun j => m0Of X u u' (τ j) (Q (τ j)) (Qi (τ j))) := by sorry
