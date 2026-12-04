-- Prove2me | Theorems.hex_ea.hex_b7.Thm_Formalism_L2_SG_Pf_Act_mk_eq_of_eqv
-- name    : Formalism.L2.SG.Pf.Act.mk_eq_of_eqv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:45:52.343578+00:00
-- url     : https://prove2.me/theorems/eab7621d-6830-5041-ad13-11d48e6316ff
-- title:
--   Act: mk eq of eqv
-- statement:
--   The Act construction uses the mk eq of eqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LatSpanLeSpan.lean#L399-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LatSpanLeSpan.lean#L399-L408

import Mathlib
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}

theorem Formalism.L2.SG.Pf.Act.mk_eq_of_eqv {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} {q p : GCar X u u' F0 F0' Λ Λ'}
    (hTR : ToTermRel X u u' F0 F0') (h : Relation.EqvGen (GRel X u u' F0 F0' Λ Λ') q p) :
    (TermDef.mk Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u') ⟨mapLF q.1.2 (lf D F0'), q.2.2.2.2⟩ :
      TermDef.TermQ Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u')) =
      TermDef.mk Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u') ⟨mapLF p.1.2 (lf D F0'), p.2.2.2.2⟩ := by sorry
