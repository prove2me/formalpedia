-- Prove2me | Theorems.hex_f6.hex_a9.Thm_Formalism_IndefR_Links_primRows3_data
-- name    : Formalism.IndefR.Links.primRows3_data
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:26:01.097622+00:00
-- url     : https://prove2.me/theorems/f6a9b178-f3b2-55ff-acd0-d48b1e619b4e
-- title:
--   Links: prim Rows3 data
-- statement:
--   The Links construction uses the prim Rows3 data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrimitivePackageFullHecke.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PrimitivePackageFullHecke.lean#L50-L51

import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_1b.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_NearConstantMultiplicities
import Definitions.hex_cc.hex_85.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsBaseLevel
import Definitions.hex_b6.hex_bf.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitivePackageFullHecke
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
open Formalism.IndefR.Cx Formalism.L2.Geo Formalism.MainNotions
variable [IsTotallyComplex D.what₂.LL] {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem Formalism.IndefR.Links.primRows3_data {s : ℕ} (hOk : A3.fam3.Ok3 s) (hsep : A3.fam3.TypesSep3) {R : RealDat3 D A3 Ks} {F : Face3 D A3}
    (hC : R.WeakCharacterisation F) (hP : PrimRows3 R F) : (primRows3 hOk hsep R F hC hP).toIndefData = (R.toCx3 F).data F.cr false := by sorry
