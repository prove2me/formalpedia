-- Prove2me | Theorems.hex_df.hex_db.Thm_Formalism_MainNotions_N_JsetEmb_de_rham_mul_mul
-- name    : Formalism.MainNotions.N.JsetEmb.de_rham_mul_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:15:13.671352+00:00
-- url     : https://prove2.me/theorems/dfdb4d6e-a6e8-5c3a-b59b-ee2042b573a4
-- title:
--   Jset Emb: de rham mul mul
-- statement:
--   The Jset Emb construction uses the de rham mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L183-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L183-L190

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.WeaklyAdmissibleFiltrations Module Polynomial TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem Formalism.MainNotions.N.JsetEmb.de_rham_mul_mul (c d : K) : mulVdR (Qp := Qp) (LL := LL) (V := V) (BdR := BdR) (c * d) =
    mulVdR (Qp := Qp) (LL := LL) (V := V) (BdR := BdR) c * mulVdR (Qp := Qp) (LL := LL) (V := V) (BdR := BdR) d := by sorry
