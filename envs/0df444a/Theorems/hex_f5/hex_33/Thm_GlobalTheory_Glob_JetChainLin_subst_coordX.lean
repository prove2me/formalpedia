-- Prove2me | Theorems.hex_f5.hex_33.Thm_GlobalTheory_Glob_JetChainLin_subst_coordX
-- name    : GlobalTheory.Glob.JetChainLin.subst_coordX
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:06:27.469654+00:00
-- url     : https://prove2.me/theorems/f533f843-8360-5608-bb4f-0ea203dbf90d
-- title:
--   Jet Chain Lin: subst coord X
-- statement:
--   The Jet Chain Lin construction uses the subst coord X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetCCompSubst.lean#L81-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetCCompSubst.lean#L81-L103

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivAt0CompMem
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open scoped ContDiff
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.JetChainLin
variable {ι : Type} [Fintype ι] {a b : ℕ}
omit [Fintype ι]

theorem GlobalTheory.Glob.JetChainLin.subst_coordX (g : ι → Matrix (Fin a) (Fin a) ℂ) (h : ι → Matrix (Fin b) (Fin b) ℂ) (k : DVar ι a b) :
    subst g h (coordX k) =
      ∑ p : Fin b × Fin a, (h k.1 p.1 k.2.1 * g k.1 k.2.2 p.2) • coordX (k.1, p.1, p.2) := by sorry
