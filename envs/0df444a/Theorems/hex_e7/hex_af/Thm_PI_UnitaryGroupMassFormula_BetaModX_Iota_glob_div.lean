-- Prove2me | Theorems.hex_e7.hex_af.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_glob_div
-- name    : PI.UnitaryGroupMassFormula.BetaModX.Iota.glob_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:58:46.987447+00:00
-- url     : https://prove2.me/theorems/e7af0057-5a48-4674-9325-bb33f01ea31a
-- title:
--   Iota: glob div
-- statement:
--   The Iota construction uses the glob div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L216-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L216-L247

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX PI.UnitaryGroupMassFormula.BetaModX.Iota
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.BetaModX.Iota.glob_div (Λ : Submodule (𝓞 E) S.V) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (g : ℕ) (hg : g ≠ 0)
    {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (hfix : IsFixedConv Λ g F)
    (hadm : IsAdmissible Λ g F F') (w : S.V) (hwΛ : w ∈ Λ) (hwo : w ∈ orth S (Xsp F')) (e : S.V)
    (heΛ : e ∈ Λ) (heX : e ∈ Xsp F) : S.hT w e ∈ Submodule.span (𝓞 E) {((g : 𝓞 E) : E)} := by sorry
