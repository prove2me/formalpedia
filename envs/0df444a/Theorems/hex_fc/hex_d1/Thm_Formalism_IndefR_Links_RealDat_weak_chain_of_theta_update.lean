-- Prove2me | Theorems.hex_fc.hex_d1.Thm_Formalism_IndefR_Links_RealDat_weak_chain_of_theta_update
-- name    : Formalism.IndefR.Links.RealDat.weak_chain_of_theta_update
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:51:54.721163+00:00
-- url     : https://prove2.me/theorems/fcd1fda0-4538-5c41-8465-671f8b6de449
-- title:
--   Real Dat: weak chain of theta update
-- statement:
--   The Real Dat construction uses the weak chain of theta update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L274-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L274-L276

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
open Formalism.IndefR.Links.RealDat
variable {R : RealDat D A Ks}

theorem Formalism.IndefR.Links.RealDat.weak_chain_of_theta_update (h : R.IsChainW) (ωP vacP vP ioP thF thG) : (R.upd4 ωP vacP vP ioP thF thG).IsChainW := by sorry
