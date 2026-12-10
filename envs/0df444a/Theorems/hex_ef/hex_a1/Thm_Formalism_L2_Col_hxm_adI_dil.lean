-- Prove2me | Theorems.hex_ef.hex_a1.Thm_Formalism_L2_Col_hxm_adI_dil
-- name    : Formalism.L2.Col.hxm_adI_dil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:33:32.332639+00:00
-- url     : https://prove2.me/theorems/efa12871-92b3-5f71-b0a0-2435605f27e9
-- title:
--   Col: hxm ad I dil
-- statement:
--   The Col construction uses the hxm ad I dil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvC.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvC.lean#L40-L47

import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_ab.hex_80.Def_Formalism_LocalToGlobal_Columns_TiedMvC
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec} {u : D.what₂.Word} {A : CF.AtTTied u} {P : ∀ i hi, CF.LvTied u A i hi} (H : CH.HermCols D) (M : AtTMovesC A P)

theorem Formalism.L2.Col.hxm_adI_dil (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m) (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (c : (D.mem u).C.cls i)
    (h : Formalism.L2.Herm.AdStep D.sp.cm.sig (D.sp.X i).gram (H.lev u i h1 hm).U ((H.cls u i h1 hm).y c)
      ((H.cls u i h1 hm).y ((D.fm u).dil i v a c))
      (Formalism.L2.Forms.reGL (CF.rankN D i hm).symm _ (M.dilG i hm v a c).1) (H.vT u v).1) :
    CH.AdI D H u i h1 hm c ((D.fm u).dil i v a c) (M.toMoves.dilG i v a c) v := by sorry
