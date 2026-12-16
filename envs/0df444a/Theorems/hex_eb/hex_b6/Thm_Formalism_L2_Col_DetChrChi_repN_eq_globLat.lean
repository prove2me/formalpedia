-- Prove2me | Theorems.hex_eb.hex_b6.Thm_Formalism_L2_Col_DetChrChi_repN_eq_globLat
-- name    : Formalism.L2.Col.DetChrChi.repN_eq_globLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:04:24.421428+00:00
-- url     : https://prove2.me/theorems/ebb66dd9-b091-57ce-b6df-70be193e5355
-- title:
--   Det Chr Chi: rep N eq glob Lat
-- statement:
--   The Det Chr Chi construction uses the rep N eq glob Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrChi.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrChi.lean#L66-L76

import Definitions.hex_63.hex_3b.Def_Formalism_LocalToGlobal_Columns_DetChrOfChi
import Definitions.hex_e9.hex_48.Def_Formalism_LocalToGlobal_Columns_Target
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_bf.hex_a3.Def_Formalism_LocalToGlobal_Columns_DetChrChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.DetChrChi
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)

theorem Formalism.L2.Col.DetChrChi.repN_eq_globLat (hc : CMData X.F X.E) (u : Pr.Word) (j : ℕ) (hS : DecoPtSurj hc (R.N j) (Pr.vT u) Pr.vGs)
    (cl : StCl W Λ u j) :
    repN W Λ u j cl = Formalism.UG.CS.globLat (F := X.F) (repPt W Λ hc u j cl) (stdLat X.E (R.N j)) := by sorry
