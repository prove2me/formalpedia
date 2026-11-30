-- Prove2me | Theorems.hex_ef.hex_ba.Thm_GlobalTheory_CompanionTheory_RgGuCore_gen_core_meet
-- name    : GlobalTheory.CompanionTheory.RgGuCore.gen_core_meet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:05.717329+00:00
-- url     : https://prove2.me/theorems/efbadefb-84f3-55b5-a342-bb1626261f38
-- title:
--   Rg Gu Core: gen core meet
-- statement:
--   The Rg Gu Core construction uses the gen core meet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfNotInCodimOneSubmodule.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfNotInCodimOneSubmodule.lean#L39-L47

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_e2.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfNotInCodimOneSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgGuCore

theorem GlobalTheory.CompanionTheory.RgGuCore.gen_core_meet {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (T : Submodule ℂ V) (hT : Module.rank ℂ (V ⧸ T) ≤ 1)
    (A C : Subrepresentation ρ)
    (hmod : (A ⊔ C).toSubmodule ⊓ T ≤ A.toSubmodule ⊓ T ⊔ C.toSubmodule ⊓ T)
    (hA : ¬ A.toSubmodule ≤ T) (hC : ¬ C.toSubmodule ≤ T) :
    ¬ (A ⊓ C).toSubmodule ≤ T := by sorry
