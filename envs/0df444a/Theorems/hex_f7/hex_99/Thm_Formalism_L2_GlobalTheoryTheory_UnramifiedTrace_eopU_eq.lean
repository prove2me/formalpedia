-- Prove2me | Theorems.hex_f7.hex_99.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_eopU_eq
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.eopU_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:17:36.670836+00:00
-- url     : https://prove2.me/theorems/f79907e9-3429-5491-b99f-b005ac127192
-- title:
--   Unramified Trace: eop U eq
-- statement:
--   The Unramified Trace construction uses the eop U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/EopUEq.lean#L97-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/EopUEq.lean#L97-L119

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_NatTr0Sum
import Definitions.hex_92.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_EopUEq
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.eopU_eq (T : Forms0 D u) (v : (D.mem u).A.vT) (ψ : Fn D u 0)
    {G : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) → Fr D 0 (Nat.zero_le _) → ℂ}
    (hG : G ∈ AdFun T.cls0.lev (embT D))
    (hψ : ∀ c, ψ c = fun s => G (T.cls0.y c) (T.val0.eY s)) (c : (D.mem u).C.cls 0)
    (γ : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) → UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (η : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) →
      UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (κ : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) → T.cls0.lev.U)
    (Mu : ∀ g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c),
      {x : (D.fm u).lv 0 v ((D.fm u).dn 0 v c g) // (D.fm u).fv 0 v ((D.fm u).dn 0 v c g) x = 1} →
        UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hmv : DnMvs T v c γ η κ) (hMu : ∀ g x, IsUpMvF T v ((D.fm u).dn 0 v c g) x.1 (Mu g x)) :
    Eop D u 0 v (Uop D u 0 v ψ) c = fun s => ∑ p : PE D u v c,
      G (T.cls0.y c * hcomp T (η p.1.1) (κ p.1.1) (Mu p.1.1 p.2)) (T.val0.eY s) := by sorry
