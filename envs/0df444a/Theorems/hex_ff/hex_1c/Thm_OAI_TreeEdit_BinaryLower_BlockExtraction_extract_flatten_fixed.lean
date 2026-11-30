-- Prove2me | Theorems.hex_ff.hex_1c.Thm_OAI_TreeEdit_BinaryLower_BlockExtraction_extract_flatten_fixed
-- name    : OAI.TreeEdit.BinaryLower.BlockExtraction.extract_flatten_fixed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:22:14.882977+00:00
-- url     : https://prove2.me/theorems/ff1c9928-56ae-4cab-848a-40fd74612ea6
-- title:
--   Extracting a block from a concatenation of equal-width blocks
-- statement:
--   Let $X_0,\dots,X_{n-1}$ be lists all of length $B$, and $X_0X_1\cdots X_{n-1}$ their concatenation. Then for every $i<n$,
--   $$
--   \bigl(X_0X_1\cdots X_{n-1}\bigr)[iB,\ iB+B)=X_i ,
--   $$
--   where $w[s,s+B)$ drops the first $s$ letters of $w$ and keeps the next $B$.
--
--   The $i$-th window of width $B$ is exactly the $i$-th block.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/BlockExtraction.lean#L22-L41

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.BlockExtraction

theorem OAI.TreeEdit.BinaryLower.BlockExtraction.extract_flatten_fixed {α : Type*} (blocks : List (List α)) (B : ℕ)
    (hB : ∀ z ∈ blocks, z.length = B) (i : ℕ) (hi : i < blocks.length) :
    (blocks.flatten.drop (i * B)).take B = blocks[i] := by sorry
