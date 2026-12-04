-- Prove2me | Theorems.hex_e4.hex_71.Thm_CrossDiaZero_pr_tr
-- name    : CrossDiaZero.pr_tr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:23.113008+00:00
-- url     : https://prove2.me/theorems/e47153a7-27ae-5f38-bb2e-7e9fc7a97dbf
-- title:
--   Cross Dia Zero: pr tr
-- statement:
--   The Cross Dia Zero construction uses the pr tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/Common.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/Common.lean#L70-L82

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_67.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Common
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
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix
variable {D : D7} {u : D.what₂.Word}

theorem CrossDiaZero.pr_tr (T : Forms0 D u) (v : (D.mem u).A.vT) (c c' : (D.mem u).C.cls 0)
    (g : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E)
    (hg : mulLat g (Ld D u 0 (Nat.zero_le _) c) = Ld D u 0 (Nat.zero_le _) c')
    (z z' : ↥(Ld D u 0 (Nat.zero_le _) c)) (hzz : T.lv0.pr v c z = T.lv0.pr v c z')
    (hz : g *ᵥ z.1 ∈ Ld D u 0 (Nat.zero_le _) c') (hz' : g *ᵥ z'.1 ∈ Ld D u 0 (Nat.zero_le _) c') :
    T.lv0.pr v c' ⟨_, hz⟩ = T.lv0.pr v c' ⟨_, hz'⟩ := by sorry
