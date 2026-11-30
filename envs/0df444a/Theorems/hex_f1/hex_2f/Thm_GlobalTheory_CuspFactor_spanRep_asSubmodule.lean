-- Prove2me | Theorems.hex_f1.hex_2f.Thm_GlobalTheory_CuspFactor_spanRep_asSubmodule
-- name    : GlobalTheory.CuspFactor.spanRep_asSubmodule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:28:26.881461+00:00
-- url     : https://prove2.me/theorems/f12fcbb9-a34e-5812-866a-8d132779187d
-- title:
--   Cusp Factor: span Rep as Submodule
-- statement:
--   The Cusp Factor construction uses the span Rep as Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L58-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L58-L79

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {G V W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CuspFactor.spanRep_asSubmodule (τ : Representation ℂ G V) (ρ : Representation ℂ G W) (hρ : ρ.IsIrreducible) :
    (spanRep τ ρ).asSubmodule = isotypicComponent (MonoidAlgebra ℂ G) τ.asModule ρ.asModule := by sorry
