-- Prove2me | Theorems.hex_ef.hex_6a.Thm_Formalism_L2_Col_clS_phi_bd
-- name    : Formalism.L2.Col.clS_phi_bd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:31.167272+00:00
-- url     : https://prove2.me/theorems/ef6a8d6e-f71e-58f0-95fc-ab524c4bb290
-- title:
--   Col: cl S phi bd
-- statement:
--   The Col construction uses the cl S phi bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L315-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L315-L327

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {n' n c : ℕ}

theorem Formalism.L2.Col.clS_phi_bd {a e : ℕ} {y : HomE E n' n} (hy : ∀ s l, IntAt P ((q : E) ^ a * y (Pi.single s 1) l))
    {r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))} (hre : ∀ s s', IntAt P ((q : E) ^ e * r (Pi.single s 1) s'))
    {t : Loc.FC n' (c + 1) n c → E} (p : Loc.FC n' (c + 1) n c)
    (ht : ∀ p' : Loc.FC n' (c + 1) n c, p'.1.2.1 - n' < p.1.2.1 - n' → IntAt P ((q : E) ^ (a + (p'.1.2.1 - n' + 1) * e) * t p')) :
    IntAt P ((q : E) ^ (a + (p.1.2.1 - n' + 1) * e) * clS_phi y r t p) := by sorry
