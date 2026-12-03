-- Prove2me | Theorems.hex_fb.hex_68.Thm_Formalism_L2_Col_heckeOperators_commute_of_paths
-- name    : Formalism.L2.Col.heckeOperators_commute_of_paths
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:30:12.527548+00:00
-- url     : https://prove2.me/theorems/fb68da13-c426-5742-8db0-3502fdcda27a
-- title:
--   Col: hecke Operators commute of paths
-- statement:
--   The Col construction uses the hecke Operators commute of paths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardFilterNeighboursEqPaths.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardFilterNeighboursEqPaths.lean#L52-L61

import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}

theorem Formalism.L2.Col.heckeOperators_commute_of_paths (c : DecoPts S E n ST SG) (P Q : Ideal (𝓞 E)) (i j : ℕ)
    (h : ∀ d f : DecoSet E n ST SG, decorationPathCount P Q i j d f = decorationPathCount Q P j i d f) :
    Commute (heckeD c P i).op (heckeD c Q j).op := by sorry
