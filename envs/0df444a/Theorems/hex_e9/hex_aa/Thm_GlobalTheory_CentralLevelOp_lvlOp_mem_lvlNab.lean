-- Prove2me | Theorems.hex_e9.hex_aa.Thm_GlobalTheory_CentralLevelOp_lvlOp_mem_lvlNab
-- name    : GlobalTheory.CentralLevelOp.lvlOp_mem_lvlNab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:05.835426+00:00
-- url     : https://prove2.me/theorems/e9aa5efb-40e0-5704-ad86-6ee86841218e
-- title:
--   Central Level Op: lvl Op mem lvl Nab
-- statement:
--   The Central Level Op construction uses the lvl Op mem lvl Nab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralGroupAlgebraOpPreservesIntegralLevelForms.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralGroupAlgebraOpPreservesIntegralLevelForms.lean#L15-L28

import Mathlib
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralGroupAlgebraOpPreservesIntegralLevelForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.CentralLevelOp
open Formalism.DivisionValues Formalism.L2.DIV

theorem GlobalTheory.CentralLevelOp.lvlOp_mem_lvlNab : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (v0 : NumberField.InfinitePlace K), Formalism.DivisionValues.IsConjAt v0 →
    ∀ (S : Formalism.L2.DIV.CSD K), (S.H.map v0.embedding).PosDef →
    ∀ (G : Type) [Group G] [Fintype G] (r : Representation K G S.Forms), S.ActGood r →
    ∀ (P : Subgroup G) (ψ : P →* Kˣ) (a : MonoidAlgebra K G), (∀ b, a * b = b * a) → (∀ t : G, ∃ n : ℤ, a.coeff t = n) →
    ∀ x ∈ S.lvlNab r P ψ, (S.lvlOp r P ψ a).mulVec x ∈ S.lvlNab r P ψ := by sorry
