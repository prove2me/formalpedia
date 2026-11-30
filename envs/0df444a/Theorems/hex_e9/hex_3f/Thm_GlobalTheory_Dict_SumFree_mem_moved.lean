-- Prove2me | Theorems.hex_e9.hex_3f.Thm_GlobalTheory_Dict_SumFree_mem_moved
-- name    : GlobalTheory.Dict.SumFree.mem_moved
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:40:41.8169+00:00
-- url     : https://prove2.me/theorems/e93f776d-6a33-4194-9f66-16b06d698276
-- title:
--   Sum Free: mem moved
-- statement:
--   The Sum Free construction uses the mem moved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L293-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L293-L334

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {D : SW.Level X} {M : ℕ} {𝔐 𝔍 𝔞 : Ideal (𝓞 E)} {α : 𝓞 E} {Λ Λ' Λ'' : Lt E n}
  {L N : Lt E r} {y : Matrix (Fin n) (Fin r) E}
variable (hM : (M : 𝓞 E) ∈ D.𝔪) (h𝔪 : D.𝔪 = 𝔐 * 𝔍) (hc : IsCoprime 𝔐 𝔍) (h0 : α ≠ 0)
  (hα : Ideal.span {α} = 𝔍 * 𝔞) (h𝔞 : IsCoprime 𝔞 (Ideal.span {(M : 𝓞 E)}))
  (hΛ : Λ ∈ Vset E n M) (hΛ' : Λ' ∈ Vset E n M) (hΛ'' : Λ'' ∈ Vset E n 1)
  (hm : Moves (lowD r n (cc (α : E) / (α : E))) Λ Λ'')
  (h1 : (𝔍 * conjI 𝔍) • Λ'' ≤ Λ') (h2 : (𝔍 * conjI 𝔍) • Λ' ≤ Λ'') (hL : L ∈ D.lats)
include hM h𝔪 hc h0 hα h𝔞 hΛ hΛ' hΛ'' hm h2 hL

theorem GlobalTheory.Dict.SumFree.mem_moved (hy : y ∈ tens Λ' ((Ideal.span {2} * conjI D.𝔪) • L))
    (hu : ∀ k : Fin n, (k : ℕ) < r → Cong X D.𝔪 (y k) 0)
    (hk : ∀ k : Fin n, r ≤ (k : ℕ) → Cong X 𝔐 (y k) 0) : y ∈ tens Λ'' (D.sh L) := by sorry
