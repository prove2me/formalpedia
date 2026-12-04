-- Prove2me | Theorems.hex_f9.hex_55.Thm_Formalism_L2_SG_Pf_Carrier_carrierData_of_parts
-- name    : Formalism.L2.SG.Pf.Carrier.carrierData_of_parts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:16:46.820964+00:00
-- url     : https://prove2.me/theorems/f9555b12-3699-5a84-8ee7-5b66eff12b8a
-- title:
--   Carrier: carrier Data of parts
-- statement:
--   The Carrier construction uses the carrier Data of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierParts.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierParts.lean#L84-L93

import Mathlib
import Definitions.hex_99.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierCut
import Definitions.hex_da.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] instCM
attribute [instance] Parts.pN Parts.pI Parts.qN Parts.qI Parts.pF Parts.qF
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.Pf.Carrier.carrierData_of_parts (P : Parts X u u') (sc : ℝ) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k)
    (FdN FdN' : Set X.B.I.Ginf) (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (C₄ jn CA : ℝ)
    (G0 : Formalism.FourierDecayAlt.Sz.Glob (InfinitePlace D.host.E)) (de de' : ℕ → ℝ) (l : ℕ) (C₆ : ℝ)
    (h1 : P.Pins CA G0 de de' l) (h2 : P.Built) (h3 : P.FromX) (h4 : P.Base i0 i0')
    (h5 : P.Top sc i0 i0' FdN FdN' νq) (h6 : P.Joint sc i0 i0' νq) (h7 : P.Inputs C₄ C₆ sc i0 i0' FdN FdN' νq)
    (h8 : P.Energy jn) :
    CarrierData X u u' sc i0 i0' FdN FdN' νq C₄ jn CA G0 de de' l C₆ := by sorry
