-- Prove2me | Theorems.hex_ef.hex_d1.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__mem_uRL_24876ac15cfc
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__mem_uRL_24876ac15cfc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T10:55:02.280484+00:00
-- url     : https://prove2.me/theorems/efd1512f-67b4-5933-be9b-40dc6299d51b
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  mem u RL 24876ac15cfc: P2 M Upper Theory TNZ Grp Iwahori  mem u RL 24876ac15cfc
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  mem u RL 24876ac15cfc construction uses the P2 M Upper Theory TNZ Grp Iwahori  mem u RL 24876ac15cfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L46-L62

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
open UpperTheory.TNZ.Grp.Iwahori₂

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__mem_uRL_24876ac15cfc {R : Type} [CommRing R] (X : GL (Fin n) R) :
    X ∈ unipRadLower R G.e ↔ ∀ i j, (G.bl i < G.bl j → (X : Matrix (Fin n) (Fin n) R) i j = 0) ∧
      (G.bl i = G.bl j → (X : Matrix (Fin n) (Fin n) R) i j = if i = j then 1 else 0) := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«mem_uRL» := P2M_UpperTheory_TNZ_Grp_Iwahori__mem_uRL_24876ac15cfc
