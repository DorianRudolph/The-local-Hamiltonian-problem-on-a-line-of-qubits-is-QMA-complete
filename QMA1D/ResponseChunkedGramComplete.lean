import QMA1D.ResponseBlockCoverage
import QMA1D.ResponseChunkedGramPrefix
import QMA1D.ResponseChunkedGramCandidateTotal
import QMA1D.GramGroups.Group00B
import QMA1D.GramGroups.Group00C
import QMA1D.GramGroups.Group00D
import QMA1D.GramGroups.Group01
import QMA1D.GramGroups.Group02
import QMA1D.GramGroups.Group03
import QMA1D.GramGroups.Group04
import QMA1D.GramGroups.Group05
import QMA1D.GramGroups.Group06
import QMA1D.GramGroups.Group07
import QMA1D.GramGroups.Group08
import QMA1D.GramGroups.Group09
import QMA1D.GramGroups.Group10
import QMA1D.GramGroups.Group11
import QMA1D.GramGroups.Group12
import QMA1D.GramGroups.Group13
import QMA1D.GramGroups.Group14
import QMA1D.GramGroups.Group15
import QMA1D.GramGroups.Group16
import QMA1D.GramGroups.Group17
import QMA1D.GramGroups.Group18
import QMA1D.GramGroups.Group19
import QMA1D.GramGroups.Group20
import QMA1D.GramGroups.Group21
import QMA1D.GramGroups.Group22
import QMA1D.GramGroups.Group23
import QMA1D.GramGroups.Group24
import QMA1D.GramGroups.Group25
import QMA1D.GramGroups.Group26
import QMA1D.GramGroups.Group27
import QMA1D.GramGroups.Group28
import QMA1D.GramGroups.Group29
import QMA1D.GramGroups.Group30
import QMA1D.GramGroups.Group31

/-! All exact numerical Gram comparisons and their packed sum. -/

namespace QMA1D

private theorem responseGramChunkTable_upTo8 (b : Fin 1023) (hb : b.val < 8) : responseGramChunkMatches b :=
  responseGramChunkTable_prefix ⟨b.val, hb⟩

private theorem responseGramChunkTable_upTo16 : ∀ b : Fin 1023, b.val < 16 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 8) (length := 8)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo8 responseGramChunkTable_group_00B

private theorem responseGramChunkTable_upTo24 : ∀ b : Fin 1023, b.val < 24 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 16) (length := 8)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo16 responseGramChunkTable_group_00C

private theorem responseGramChunkTable_upTo32 : ∀ b : Fin 1023, b.val < 32 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 24) (length := 8)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo24 responseGramChunkTable_group_00D

private theorem responseGramChunkTable_upTo64 : ∀ b : Fin 1023, b.val < 64 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 32) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo32 responseGramChunkTable_group_01

private theorem responseGramChunkTable_upTo96 : ∀ b : Fin 1023, b.val < 96 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 64) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo64 responseGramChunkTable_group_02

private theorem responseGramChunkTable_upTo128 : ∀ b : Fin 1023, b.val < 128 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 96) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo96 responseGramChunkTable_group_03

private theorem responseGramChunkTable_upTo160 : ∀ b : Fin 1023, b.val < 160 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 128) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo128 responseGramChunkTable_group_04

private theorem responseGramChunkTable_upTo192 : ∀ b : Fin 1023, b.val < 192 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 160) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo160 responseGramChunkTable_group_05

private theorem responseGramChunkTable_upTo224 : ∀ b : Fin 1023, b.val < 224 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 192) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo192 responseGramChunkTable_group_06

private theorem responseGramChunkTable_upTo256 : ∀ b : Fin 1023, b.val < 256 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 224) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo224 responseGramChunkTable_group_07

private theorem responseGramChunkTable_upTo288 : ∀ b : Fin 1023, b.val < 288 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 256) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo256 responseGramChunkTable_group_08

private theorem responseGramChunkTable_upTo320 : ∀ b : Fin 1023, b.val < 320 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 288) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo288 responseGramChunkTable_group_09

private theorem responseGramChunkTable_upTo352 : ∀ b : Fin 1023, b.val < 352 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 320) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo320 responseGramChunkTable_group_10

private theorem responseGramChunkTable_upTo384 : ∀ b : Fin 1023, b.val < 384 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 352) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo352 responseGramChunkTable_group_11

private theorem responseGramChunkTable_upTo416 : ∀ b : Fin 1023, b.val < 416 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 384) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo384 responseGramChunkTable_group_12

private theorem responseGramChunkTable_upTo448 : ∀ b : Fin 1023, b.val < 448 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 416) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo416 responseGramChunkTable_group_13

private theorem responseGramChunkTable_upTo480 : ∀ b : Fin 1023, b.val < 480 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 448) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo448 responseGramChunkTable_group_14

private theorem responseGramChunkTable_upTo512 : ∀ b : Fin 1023, b.val < 512 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 480) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo480 responseGramChunkTable_group_15

private theorem responseGramChunkTable_upTo544 : ∀ b : Fin 1023, b.val < 544 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 512) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo512 responseGramChunkTable_group_16

private theorem responseGramChunkTable_upTo576 : ∀ b : Fin 1023, b.val < 576 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 544) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo544 responseGramChunkTable_group_17

private theorem responseGramChunkTable_upTo608 : ∀ b : Fin 1023, b.val < 608 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 576) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo576 responseGramChunkTable_group_18

private theorem responseGramChunkTable_upTo640 : ∀ b : Fin 1023, b.val < 640 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 608) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo608 responseGramChunkTable_group_19

private theorem responseGramChunkTable_upTo672 : ∀ b : Fin 1023, b.val < 672 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 640) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo640 responseGramChunkTable_group_20

private theorem responseGramChunkTable_upTo704 : ∀ b : Fin 1023, b.val < 704 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 672) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo672 responseGramChunkTable_group_21

private theorem responseGramChunkTable_upTo736 : ∀ b : Fin 1023, b.val < 736 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 704) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo704 responseGramChunkTable_group_22

private theorem responseGramChunkTable_upTo768 : ∀ b : Fin 1023, b.val < 768 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 736) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo736 responseGramChunkTable_group_23

private theorem responseGramChunkTable_upTo800 : ∀ b : Fin 1023, b.val < 800 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 768) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo768 responseGramChunkTable_group_24

private theorem responseGramChunkTable_upTo832 : ∀ b : Fin 1023, b.val < 832 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 800) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo800 responseGramChunkTable_group_25

private theorem responseGramChunkTable_upTo864 : ∀ b : Fin 1023, b.val < 864 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 832) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo832 responseGramChunkTable_group_26

private theorem responseGramChunkTable_upTo896 : ∀ b : Fin 1023, b.val < 896 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 864) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo864 responseGramChunkTable_group_27

private theorem responseGramChunkTable_upTo928 : ∀ b : Fin 1023, b.val < 928 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 896) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo896 responseGramChunkTable_group_28

private theorem responseGramChunkTable_upTo960 : ∀ b : Fin 1023, b.val < 960 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 928) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo928 responseGramChunkTable_group_29

private theorem responseGramChunkTable_upTo992 : ∀ b : Fin 1023, b.val < 992 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 960) (length := 32)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo960 responseGramChunkTable_group_30

private theorem responseGramChunkTable_upTo1023 : ∀ b : Fin 1023, b.val < 1023 → responseGramChunkMatches b :=
  responseCoveredPrefix_extend (start := 992) (length := 31)
    responseGramChunkMatches (by decide) responseGramChunkTable_upTo992 responseGramChunkTable_group_31

theorem responseGramChunkTable_complete (b : Fin 1023) : responseGramChunkMatches b :=
  responseGramChunkTable_upTo1023 b b.isLt

theorem responsePackedGramChunkTable_complete :
    (∑ b, responsePackedGramBlockOfChunks responseActionChunkTable b) =
      responsePackMatrix responseGramPackingRadius responseGramNumerator :=
  responsePackedGram_total_of_table responseGramChunkTable_complete responseGramChunkTable_total

end QMA1D
