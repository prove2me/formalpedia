-- Prove2me | Theorems.hex_f5.hex_71.Thm_UpperTheory_V_Pa_selmer_second_exists_ultrafilter_limit
-- name    : UpperTheory.V.Pa.selmer_second_exists_ultrafilter_limit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:26:14.369657+00:00
-- url     : https://prove2.me/theorems/f571525f-ff7f-509a-8aeb-97e35241e315
-- title:
--   Pa: selmer second exists ultrafilter limit
-- statement:
--   The Pa construction uses the selmer second exists ultrafilter limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SelmerSecondExistsUltrafilterLimit.lean#L51-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SelmerSecondExistsUltrafilterLimit.lean#L51-L89

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_fd.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelmerSecondClosedUnderLimits
import Definitions.hex_e2.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelRed
import Definitions.hex_8f.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_CocFin
import Definitions.hex_5b.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_RhoHom
import Definitions.hex_5e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AmFin
import Definitions.hex_7b.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraFin
import Definitions.hex_65.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SubgroupQuot
import Definitions.hex_99.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelmerSecondExistsUltrafilterLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.selmer_second_exists_ultrafilter_limit :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (U : Ultrafilter ℕ) (z : ℕ → G.G₀ → Matrix (Fin n) (Fin n) (DD x.A k.g)), TopFG G.Γ → (U : Filter ℕ) ≤ atTop → (∀ m, (fun g => (z m g).map (x.redD k.g m)) ∈ Sel2 h (x.Am m) k) → ∃ Ψ ∈ Sel2 h x.A k, ∀ j, ∀ᶠ m in (U : Filter ℕ), ∀ g, (Ψ g).map (x.redD k.g j) = (z m g).map (x.redD k.g j) := by sorry
