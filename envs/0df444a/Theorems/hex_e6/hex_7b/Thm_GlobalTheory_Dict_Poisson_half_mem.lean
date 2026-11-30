-- Prove2me | Theorems.hex_e6.hex_7b.Thm_GlobalTheory_Dict_Poisson_half_mem
-- name    : GlobalTheory.Dict.Poisson.half_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:25:29.784467+00:00
-- url     : https://prove2.me/theorems/e67b0809-8385-5456-b6ec-2b596857c71a
-- title:
--   Poisson: half mem
-- statement:
--   The Poisson construction uses the half mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/FourierTranslatesVacuumRootsLevelPoints.lean#L341-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/FourierTranslatesVacuumRootsLevelPoints.lean#L341-L370

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW.TensVac GlobalTheory.SW.TensLat GlobalTheory.SW.Base
open scoped ComplexConjugate Real Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ}
variable {M N s : ℕ} {Λ : Lt E n} {L : Lt E r} {P Q : Ideal (𝓞 E)}

theorem GlobalTheory.Dict.Poisson.half_mem (hΛ : Λ ∈ Vset E n M) (hM : Odd M) (hMP : (M : 𝓞 E) ∈ P) (hMQ : (M : 𝓞 E) ∈ Q)
    (hc : Q ⊔ P = ⊤) (hMN : M ∣ N) (hN : ∀ v ∈ stdL E n, (N : E) • v ∈ Λ)
    {Y : Matrix (Fin n) (Fin r) E} (h1 : ∀ k, ∀ b ∈ Q, b • Y k ∈ L)
    (h2 : ∀ k, ∃ j : ℕ, ∀ t ∈ Q ^ j, ∃ u ∈ L, t • Y k = (2 * N) • u) :
    (2 : E)⁻¹ • Y ∈ tens Λ (idq P Q L) := by sorry
