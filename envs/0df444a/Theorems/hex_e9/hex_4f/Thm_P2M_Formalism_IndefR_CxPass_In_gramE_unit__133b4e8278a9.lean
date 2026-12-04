-- Prove2me | Theorems.hex_e9.hex_4f.Thm_P2M_Formalism_IndefR_CxPass_In_gramE_unit__133b4e8278a9
-- name    : P2M_Formalism_IndefR_CxPass_In_gramE_unit__133b4e8278a9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:32:41.379051+00:00
-- url     : https://prove2.me/theorems/e94f96a1-d644-5e3e-8374-5fc6536b7d18
-- title:
--   P2 M Formalism Indef R Cx Pass In gram E unit  133b4e8278a9: P2 M Formalism Indef R Cx Pass In gram E unit  133b4e8278a9
-- statement:
--   The P2 M Formalism Indef R Cx Pass In gram E unit  133b4e8278a9 construction uses the P2 M Formalism Indef R Cx Pass In gram E unit  133b4e8278a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L749-L751
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L749-L751

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)

theorem P2M_Formalism_IndefR_CxPass_In_gramE_unit__133b4e8278a9 {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
    (h1 : Function.Injective (X.iC cr b Bs.μ0)) (hn : 0 < X.nP b) : IsUnit (frameOf (X.gramE cr b)).det := by sorry

alias «Formalism».«IndefR».«CxPass».«In».«gramE_unit'» := P2M_Formalism_IndefR_CxPass_In_gramE_unit__133b4e8278a9
