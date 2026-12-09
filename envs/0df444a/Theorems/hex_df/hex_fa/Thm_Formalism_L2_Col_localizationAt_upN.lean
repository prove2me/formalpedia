-- Prove2me | Theorems.hex_df.hex_fa.Thm_Formalism_L2_Col_localizationAt_upN
-- name    : Formalism.L2.Col.localizationAt_upN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:13:36.540963+00:00
-- url     : https://prove2.me/theorems/dffa99d3-a3de-523b-89e8-8785c35e1ae0
-- title:
--   Col: localization At up N
-- statement:
--   The Col construction uses the localization At up N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L42-L47

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.localizationAt_upN {N : Submodule (𝓞 E) (Sp E n)} (hlat : Submodule.IsLattice E N) (huni : IsUnimodular (hStd E n) N)
    (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) {x : Sp E n} (hx : x ∈ N) :
    localization₂ P.asIdeal (upN P.asIdeal N x) = localization₂ P.asIdeal (upA P.asIdeal N x) := by sorry
