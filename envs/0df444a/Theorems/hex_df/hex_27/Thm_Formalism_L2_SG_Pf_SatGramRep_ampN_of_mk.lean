-- Prove2me | Theorems.hex_df.hex_27.Thm_Formalism_L2_SG_Pf_SatGramRep_ampN_of_mk
-- name    : Formalism.L2.SG.Pf.SatGramRep.ampN_of_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:28:29.087957+00:00
-- url     : https://prove2.me/theorems/df27ca59-38e5-5147-8f5b-0666a934af1a
-- title:
--   Sat Gram Rep: amp N of mk
-- statement:
--   The Sat Gram Rep construction uses the amp N of mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActRRep.lean#L94-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActRRep.lean#L94-L110

import Mathlib
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.NormCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramRep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows')
variable {F0 F0' TR cs cs'}

theorem Formalism.L2.SG.Pf.SatGramRep.ampN_of_mk (FdN FdN' : Set X.B.I.Ginf) (hA : AmpRepN F0 F0' cs cs')
    (hF : FundExists X u u' F0 F0' what₂ rows') (hO : OOIntAll X u u' F0 F0' what₂ rows')
    (t : GTerm X u u' F0 F0' what₂ rows') (p : GCar X u u' F0 F0' t.lam t.lam') (hp : t.cls = Quot.mk _ p)
    (Ω : Set X.B.I.Ginf) (hΩ : Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROset X F0 F0' t.lam t.lam' p.1.2) Ω) :
    ampN cs cs' FdN FdN' t =
      (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
       ((scl FdN FdN' (X := X) (u := u) (u' := u') * X.volK2 : ℝ) : ℂ) •
        (chiN X (kOf X u u' (cs.h (cs.base t.lam) : X.B.I.Gf) (cs'.h (cs'.base t.lam') : X.B.I.Gf) p.1.1) •
          OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ω (X.Wu u) (X.Wu u') p.1.1.1)) := by sorry
