-- Prove2me | Theorems.hex_eb.hex_81.Thm_Formalism_L2_Col_ctl_mem_JGsym
-- name    : Formalism.L2.Col.ctl_mem_JGsym
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T05:45:43.094981+00:00
-- url     : https://prove2.me/theorems/eb81342d-bece-54f5-8b42-11d83f168a3a
-- title:
--   Col: ctl mem JGsym
-- statement:
--   The Col construction uses the ctl mem JGsym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L235-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L235-L261

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ctl_mem_JGsym (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t j n : ℕ}
    (hr : k₀ + rS < r) (hkn : k₀ ≤ n) (hrn : r ≤ n) (ht : 0 < t) (hn : n ≤ r + j * t)
    {κ : Sp E n ≃ₗ[E] Sp E n} (hκ : κ ∈ GLint E n P) {H : GL (Fin n) (𝓞 E ⧸ P.asIdeal)}
    (hH : H ∈ HJsym (𝓞 E ⧸ P.asIdeal) n k₀ r t j rS hrn) (hred : ∀ x ∈ stdAt E n P, redV P (κ x) = H.1.mulVec (redV P x)) :
    κ ∈ LocE.JGsym P q k₀ rS r t n 0 := by sorry
