-- Prove2me | Theorems.hex_e8.hex_14.Thm_CompanionTheory_Rg_BcB_G3_FactorFieldP_sig_root
-- name    : CompanionTheory.Rg.BcB.G3.FactorFieldP.sig_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:06:13.613069+00:00
-- url     : https://prove2.me/theorems/e8145295-8211-539e-81cb-085ba9df536a
-- title:
--   Factor Field P: sig root
-- statement:
--   The Factor Field P construction uses the sig root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PFactorField.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PFactorField.lean#L52-L54

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_ba.hex_e1.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PFactorField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3 CompanionTheory.Rg.BcB.G3.FactorFieldP
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (Q : E[X]) [Fact (Irreducible Q)]

theorem CompanionTheory.Rg.BcB.G3.FactorFieldP.sig_root (h : Good Q) : sig Q h (AdjoinRoot.root Q) = (AdjoinRoot.root Q)⁻¹ := by sorry
