-- Prove2me | Theorems.hex_fb.hex_e0.Thm_SquareMaximality_Boundary_placedWalkVertex_wordOfFaceWalk
-- name    : SquareMaximality.Boundary.placedWalkVertex_wordOfFaceWalk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:50.414164+00:00
-- url     : https://prove2.me/theorems/fbe097e7-c15e-542e-aa5e-965d34a02fb8
-- title:
--   Boundary: placed Walk Vertex word Of Face Walk
-- statement:
--   Normalizing the word extracted from a rectangular face walk and placing
--   it at its recovered lower-left start reconstructs every visited vertex.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L363-L382
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L363-L382

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.placedWalkVertex_wordOfFaceWalk {R S t : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) (ht : t ≤ p.length) :
    placedWalkVertex (wordOfFaceWalk p) (faceWalkStartX p)
        (faceWalkStartY p) t = (p.getVert t).1 := by sorry
