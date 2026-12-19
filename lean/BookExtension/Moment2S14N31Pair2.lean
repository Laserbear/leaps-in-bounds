import BookExtension.Intervals
import BookExtension.Moment2S14N31Pair2Part0
import BookExtension.Moment2S14N31Pair2Part1
import BookExtension.Moment2S14N31Pair2Part2
import BookExtension.Moment2S14N31Pair2Part3
import BookExtension.Moment2S14N31Pair2Part4
import BookExtension.Moment2S14N31Pair2Part5
import BookExtension.Moment2S14N31Pair2Part6
import BookExtension.Moment2S14N31Pair2Part7
import BookExtension.Moment2S14N31Pair2Part8
import BookExtension.Moment2S14N31Pair2Part9
import BookExtension.Moment2S14N31Pair2Part10
import BookExtension.Moment2S14N31Pair2Part11
import BookExtension.Moment2S14N31Pair2Part12
import BookExtension.Moment2S14N31Pair2Part13
import BookExtension.Moment2S14N31Pair2Part14
import BookExtension.Moment2S14N31Pair2Part15
import BookExtension.Moment2S14N31Pair2Part16
import BookExtension.Moment2S14N31Pair2Part17
import BookExtension.Moment2S14N31Pair2Part18
import BookExtension.Moment2S14N31Pair2Part19
import BookExtension.Moment2S14N31Pair2Part20
import BookExtension.Moment2S14N31Pair2Part21
import BookExtension.Moment2S14N31Pair2Part22
import BookExtension.Moment2S14N31Pair2Part23
import BookExtension.Moment2S14N31Pair2Part24
import BookExtension.Moment2S14N31Pair2Part25
import BookExtension.Moment2S14N31Pair2Part26
import BookExtension.Moment2S14N31Pair2Part27
import BookExtension.Moment2S14N31Pair2Part28
import BookExtension.Moment2S14N31Pair2Part29
import BookExtension.Moment2S14N31Pair2Part30
import BookExtension.Moment2S14N31Pair2Part31
import BookExtension.Moment2S14N31Pair2Part32
import BookExtension.Moment2S14N31Pair2Part33
import BookExtension.Moment2S14N31Pair2Part34
import BookExtension.Moment2S14N31Pair2Part35
import BookExtension.Moment2S14N31Pair2Part36
import BookExtension.Moment2S14N31Pair2Part37
import BookExtension.Moment2S14N31Pair2Part38
import BookExtension.Moment2S14N31Pair2Part39
import BookExtension.Moment2S14N31Pair2Part40
import BookExtension.Moment2S14N31Pair2Part41
import BookExtension.Moment2S14N31Pair2Part42
import BookExtension.Moment2S14N31Pair2Part43
import BookExtension.Moment2S14N31Pair2Part44
import BookExtension.Moment2S14N31Pair2Part45
import BookExtension.Moment2S14N31Pair2Part46
import BookExtension.Moment2S14N31Pair2Part47
import BookExtension.Moment2S14N31Pair2Part48
import BookExtension.Moment2S14N31Pair2Part49
import BookExtension.Moment2S14N31Pair2Part50
import BookExtension.Moment2S14N31Pair2Part51
import BookExtension.Moment2S14N31Pair2Part52
import BookExtension.Moment2S14N31Pair2Part53
import BookExtension.Moment2S14N31Pair2Part54
import BookExtension.Moment2S14N31Pair2Part55
import BookExtension.Moment2S14N31Pair2Part56
import BookExtension.Moment2S14N31Pair2Part57
import BookExtension.Moment2S14N31Pair2Part58
import BookExtension.Moment2S14N31Pair2Part59
import BookExtension.Moment2S14N31Pair2Part60
import BookExtension.Moment2S14N31Pair2Part61
import BookExtension.Moment2S14N31Pair2Part62
import BookExtension.Moment2S14N31Pair2Part63
import BookExtension.Moment2S14N31Pair2Part64
import BookExtension.Moment2S14N31Pair2Part65
import BookExtension.Moment2S14N31Pair2Part66
import BookExtension.Moment2S14N31Pair2Part67
import BookExtension.Moment2S14N31Pair2Part68
import BookExtension.Moment2S14N31Pair2Part69
import BookExtension.Moment2S14N31Pair2Part70
import BookExtension.Moment2S14N31Pair2Part71
import BookExtension.Moment2S14N31Pair2Part72
import BookExtension.Moment2S14N31Pair2Part73
import BookExtension.Moment2S14N31Pair2Part74
import BookExtension.Moment2S14N31Pair2Part75
import BookExtension.Moment2S14N31Pair2Part76
import BookExtension.Moment2S14N31Pair2Part77
import BookExtension.Moment2S14N31Pair2Part78
import BookExtension.Moment2S14N31Pair2Part79
import BookExtension.Moment2S14N31Pair2Part80
import BookExtension.Moment2S14N31Pair2Part81
import BookExtension.Moment2S14N31Pair2Part82
import BookExtension.Moment2S14N31Pair2Part83
import BookExtension.Moment2S14N31Pair2Part84
import BookExtension.Moment2S14N31Pair2Part85
import BookExtension.Moment2S14N31Pair2Part86
import BookExtension.Moment2S14N31Pair2Part87
import BookExtension.Moment2S14N31Pair2Part88
import BookExtension.Moment2S14N31Pair2Part89
import BookExtension.Moment2S14N31Pair2Part90
import BookExtension.Moment2S14N31Pair2Part91
import BookExtension.Moment2S14N31Pair2Part92
import BookExtension.Moment2S14N31Pair2Part93
import BookExtension.Moment2S14N31Pair2Part94
import BookExtension.Moment2S14N31Pair2Part95
import BookExtension.Moment2S14N31Pair2Part96

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

private theorem expandM2S14N31Pair2 (i : ℕ) :
    chunkM2S14N31Pair2 i = combine (subM2S14N31Pair2 i) 32 := by
  unfold chunkM2S14N31Pair2 fourthGroup subM2S14N31Pair2
  rw [show (2:ℕ)^(4+1) = 32 by decide]

def pieceM2S14N31Pair2_0 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_0_0) partM2S14N31Pair2_0_1) partM2S14N31Pair2_0_2) partM2S14N31Pair2_0_3) partM2S14N31Pair2_0_4) partM2S14N31Pair2_0_5) partM2S14N31Pair2_0_7) partM2S14N31Pair2_0_8) partM2S14N31Pair2_0_9) partM2S14N31Pair2_0_11) partM2S14N31Pair2_0_13) partM2S14N31Pair2_0_16) partM2S14N31Pair2_0_17) partM2S14N31Pair2_0_18) partM2S14N31Pair2_0_19) partM2S14N31Pair2_0_20) partM2S14N31Pair2_0_21) partM2S14N31Pair2_0_23) partM2S14N31Pair2_0_25) partM2S14N31Pair2_0_27) partM2S14N31Pair2_0_29)

theorem eqM2S14N31Pair2_0 : chunkM2S14N31Pair2 0 = pieceM2S14N31Pair2_0 := by
  have a0 := startPack (subM2S14N31Pair2 0)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair2_0_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair2_0_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair2_0_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair2_0_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair2_0_4
  have a7 := joinAt 5 2 7 rfl a5 spanM2S14N31Pair2_0_5
  have a8 := joinAt 7 1 8 rfl a7 spanM2S14N31Pair2_0_7
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair2_0_8
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair2_0_9
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair2_0_11
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair2_0_13
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair2_0_16
  have a18 := joinAt 17 1 18 rfl a17 spanM2S14N31Pair2_0_17
  have a19 := joinAt 18 1 19 rfl a18 spanM2S14N31Pair2_0_18
  have a20 := joinAt 19 1 20 rfl a19 spanM2S14N31Pair2_0_19
  have a21 := joinAt 20 1 21 rfl a20 spanM2S14N31Pair2_0_20
  have a23 := joinAt 21 2 23 rfl a21 spanM2S14N31Pair2_0_21
  have a25 := joinAt 23 2 25 rfl a23 spanM2S14N31Pair2_0_23
  have a27 := joinAt 25 2 27 rfl a25 spanM2S14N31Pair2_0_25
  have a29 := joinAt 27 2 29 rfl a27 spanM2S14N31Pair2_0_27
  have a32 := joinAt 29 3 32 rfl a29 spanM2S14N31Pair2_0_29
  exact (expandM2S14N31Pair2 0).trans a32

def pieceM2S14N31Pair2_1 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_1_0) partM2S14N31Pair2_1_1) partM2S14N31Pair2_1_2) partM2S14N31Pair2_1_4) partM2S14N31Pair2_1_5) partM2S14N31Pair2_1_8) partM2S14N31Pair2_1_9) partM2S14N31Pair2_1_12) partM2S14N31Pair2_1_16) partM2S14N31Pair2_1_17) partM2S14N31Pair2_1_19) partM2S14N31Pair2_1_21) partM2S14N31Pair2_1_24) partM2S14N31Pair2_1_26)

theorem eqM2S14N31Pair2_1 : chunkM2S14N31Pair2 1 = pieceM2S14N31Pair2_1 := by
  have a0 := startPack (subM2S14N31Pair2 1)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair2_1_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair2_1_1
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair2_1_2
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair2_1_4
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair2_1_5
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair2_1_8
  have a12 := joinAt 9 3 12 rfl a9 spanM2S14N31Pair2_1_9
  have a16 := joinAt 12 4 16 rfl a12 spanM2S14N31Pair2_1_12
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair2_1_16
  have a19 := joinAt 17 2 19 rfl a17 spanM2S14N31Pair2_1_17
  have a21 := joinAt 19 2 21 rfl a19 spanM2S14N31Pair2_1_19
  have a24 := joinAt 21 3 24 rfl a21 spanM2S14N31Pair2_1_21
  have a26 := joinAt 24 2 26 rfl a24 spanM2S14N31Pair2_1_24
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair2_1_26
  exact (expandM2S14N31Pair2 1).trans a32

def pieceM2S14N31Pair2_2 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_2_0) partM2S14N31Pair2_2_1) partM2S14N31Pair2_2_2) partM2S14N31Pair2_2_3) partM2S14N31Pair2_2_4) partM2S14N31Pair2_2_6) partM2S14N31Pair2_2_9) partM2S14N31Pair2_2_11) partM2S14N31Pair2_2_16) partM2S14N31Pair2_2_17) partM2S14N31Pair2_2_18) partM2S14N31Pair2_2_20) partM2S14N31Pair2_2_22) partM2S14N31Pair2_2_25) partM2S14N31Pair2_2_28)

theorem eqM2S14N31Pair2_2 : chunkM2S14N31Pair2 2 = pieceM2S14N31Pair2_2 := by
  have a0 := startPack (subM2S14N31Pair2 2)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair2_2_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair2_2_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair2_2_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair2_2_3
  have a6 := joinAt 4 2 6 rfl a4 spanM2S14N31Pair2_2_4
  have a9 := joinAt 6 3 9 rfl a6 spanM2S14N31Pair2_2_6
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair2_2_9
  have a16 := joinAt 11 5 16 rfl a11 spanM2S14N31Pair2_2_11
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair2_2_16
  have a18 := joinAt 17 1 18 rfl a17 spanM2S14N31Pair2_2_17
  have a20 := joinAt 18 2 20 rfl a18 spanM2S14N31Pair2_2_18
  have a22 := joinAt 20 2 22 rfl a20 spanM2S14N31Pair2_2_20
  have a25 := joinAt 22 3 25 rfl a22 spanM2S14N31Pair2_2_22
  have a28 := joinAt 25 3 28 rfl a25 spanM2S14N31Pair2_2_25
  have a32 := joinAt 28 4 32 rfl a28 spanM2S14N31Pair2_2_28
  exact (expandM2S14N31Pair2 2).trans a32

def pieceM2S14N31Pair2_3 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair2_3_0) partM2S14N31Pair2_3_4) partM2S14N31Pair2_3_12) partM2S14N31Pair2_3_18) partM2S14N31Pair2_3_26)

theorem eqM2S14N31Pair2_3 : chunkM2S14N31Pair2 3 = pieceM2S14N31Pair2_3 := by
  have a0 := startPack (subM2S14N31Pair2 3)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair2_3_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair2_3_4
  have a18 := joinAt 12 6 18 rfl a12 spanM2S14N31Pair2_3_12
  have a26 := joinAt 18 8 26 rfl a18 spanM2S14N31Pair2_3_18
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair2_3_26
  exact (expandM2S14N31Pair2 3).trans a32

def pieceM2S14N31Pair2_4 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_4_0) partM2S14N31Pair2_4_1) partM2S14N31Pair2_4_2) partM2S14N31Pair2_4_3) partM2S14N31Pair2_4_4) partM2S14N31Pair2_4_5) partM2S14N31Pair2_4_7) partM2S14N31Pair2_4_9) partM2S14N31Pair2_4_12) partM2S14N31Pair2_4_16) partM2S14N31Pair2_4_17) partM2S14N31Pair2_4_18) partM2S14N31Pair2_4_20) partM2S14N31Pair2_4_22) partM2S14N31Pair2_4_25) partM2S14N31Pair2_4_29)

theorem eqM2S14N31Pair2_4 : chunkM2S14N31Pair2 4 = pieceM2S14N31Pair2_4 := by
  have a0 := startPack (subM2S14N31Pair2 4)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair2_4_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair2_4_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair2_4_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair2_4_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair2_4_4
  have a7 := joinAt 5 2 7 rfl a5 spanM2S14N31Pair2_4_5
  have a9 := joinAt 7 2 9 rfl a7 spanM2S14N31Pair2_4_7
  have a12 := joinAt 9 3 12 rfl a9 spanM2S14N31Pair2_4_9
  have a16 := joinAt 12 4 16 rfl a12 spanM2S14N31Pair2_4_12
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair2_4_16
  have a18 := joinAt 17 1 18 rfl a17 spanM2S14N31Pair2_4_17
  have a20 := joinAt 18 2 20 rfl a18 spanM2S14N31Pair2_4_18
  have a22 := joinAt 20 2 22 rfl a20 spanM2S14N31Pair2_4_20
  have a25 := joinAt 22 3 25 rfl a22 spanM2S14N31Pair2_4_22
  have a29 := joinAt 25 4 29 rfl a25 spanM2S14N31Pair2_4_25
  have a32 := joinAt 29 3 32 rfl a29 spanM2S14N31Pair2_4_29
  exact (expandM2S14N31Pair2 4).trans a32

def pieceM2S14N31Pair2_5 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair2_5_0) partM2S14N31Pair2_5_4) partM2S14N31Pair2_5_12) partM2S14N31Pair2_5_18) partM2S14N31Pair2_5_24)

theorem eqM2S14N31Pair2_5 : chunkM2S14N31Pair2 5 = pieceM2S14N31Pair2_5 := by
  have a0 := startPack (subM2S14N31Pair2 5)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair2_5_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair2_5_4
  have a18 := joinAt 12 6 18 rfl a12 spanM2S14N31Pair2_5_12
  have a24 := joinAt 18 6 24 rfl a18 spanM2S14N31Pair2_5_18
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair2_5_24
  exact (expandM2S14N31Pair2 5).trans a32

def pieceM2S14N31Pair2_6 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_6_0) partM2S14N31Pair2_6_1) partM2S14N31Pair2_6_3) partM2S14N31Pair2_6_5) partM2S14N31Pair2_6_9) partM2S14N31Pair2_6_16) partM2S14N31Pair2_6_18) partM2S14N31Pair2_6_20) partM2S14N31Pair2_6_24) partM2S14N31Pair2_6_28)

theorem eqM2S14N31Pair2_6 : chunkM2S14N31Pair2 6 = pieceM2S14N31Pair2_6 := by
  have a0 := startPack (subM2S14N31Pair2 6)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair2_6_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair2_6_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair2_6_3
  have a9 := joinAt 5 4 9 rfl a5 spanM2S14N31Pair2_6_5
  have a16 := joinAt 9 7 16 rfl a9 spanM2S14N31Pair2_6_9
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair2_6_16
  have a20 := joinAt 18 2 20 rfl a18 spanM2S14N31Pair2_6_18
  have a24 := joinAt 20 4 24 rfl a20 spanM2S14N31Pair2_6_20
  have a28 := joinAt 24 4 28 rfl a24 spanM2S14N31Pair2_6_24
  have a32 := joinAt 28 4 32 rfl a28 spanM2S14N31Pair2_6_28
  exact (expandM2S14N31Pair2 6).trans a32

def pieceM2S14N31Pair2_7 : Packet := (plus blank partM2S14N31Pair2_7_0)

theorem eqM2S14N31Pair2_7 : chunkM2S14N31Pair2 7 = pieceM2S14N31Pair2_7 := by
  have a0 := startPack (subM2S14N31Pair2 7)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair2_7_0
  exact (expandM2S14N31Pair2 7).trans a32

def pieceM2S14N31Pair2_8 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_8_0) partM2S14N31Pair2_8_1) partM2S14N31Pair2_8_2) partM2S14N31Pair2_8_3) partM2S14N31Pair2_8_4) partM2S14N31Pair2_8_5) partM2S14N31Pair2_8_7) partM2S14N31Pair2_8_9) partM2S14N31Pair2_8_11) partM2S14N31Pair2_8_13) partM2S14N31Pair2_8_16) partM2S14N31Pair2_8_18) partM2S14N31Pair2_8_20) partM2S14N31Pair2_8_23) partM2S14N31Pair2_8_26)

theorem eqM2S14N31Pair2_8 : chunkM2S14N31Pair2 8 = pieceM2S14N31Pair2_8 := by
  have a0 := startPack (subM2S14N31Pair2 8)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair2_8_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair2_8_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair2_8_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair2_8_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair2_8_4
  have a7 := joinAt 5 2 7 rfl a5 spanM2S14N31Pair2_8_5
  have a9 := joinAt 7 2 9 rfl a7 spanM2S14N31Pair2_8_7
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair2_8_9
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair2_8_11
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair2_8_13
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair2_8_16
  have a20 := joinAt 18 2 20 rfl a18 spanM2S14N31Pair2_8_18
  have a23 := joinAt 20 3 23 rfl a20 spanM2S14N31Pair2_8_20
  have a26 := joinAt 23 3 26 rfl a23 spanM2S14N31Pair2_8_23
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair2_8_26
  exact (expandM2S14N31Pair2 8).trans a32

def pieceM2S14N31Pair2_9 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_9_0) partM2S14N31Pair2_9_1) partM2S14N31Pair2_9_3) partM2S14N31Pair2_9_5) partM2S14N31Pair2_9_8) partM2S14N31Pair2_9_10) partM2S14N31Pair2_9_16) partM2S14N31Pair2_9_18) partM2S14N31Pair2_9_22) partM2S14N31Pair2_9_26)

theorem eqM2S14N31Pair2_9 : chunkM2S14N31Pair2 9 = pieceM2S14N31Pair2_9 := by
  have a0 := startPack (subM2S14N31Pair2 9)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair2_9_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair2_9_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair2_9_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair2_9_5
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair2_9_8
  have a16 := joinAt 10 6 16 rfl a10 spanM2S14N31Pair2_9_10
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair2_9_16
  have a22 := joinAt 18 4 22 rfl a18 spanM2S14N31Pair2_9_18
  have a26 := joinAt 22 4 26 rfl a22 spanM2S14N31Pair2_9_22
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair2_9_26
  exact (expandM2S14N31Pair2 9).trans a32

def pieceM2S14N31Pair2_10 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_10_0) partM2S14N31Pair2_10_1) partM2S14N31Pair2_10_3) partM2S14N31Pair2_10_5) partM2S14N31Pair2_10_8) partM2S14N31Pair2_10_10) partM2S14N31Pair2_10_13) partM2S14N31Pair2_10_18) partM2S14N31Pair2_10_22) partM2S14N31Pair2_10_26)

theorem eqM2S14N31Pair2_10 : chunkM2S14N31Pair2 10 = pieceM2S14N31Pair2_10 := by
  have a0 := startPack (subM2S14N31Pair2 10)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair2_10_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair2_10_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair2_10_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair2_10_5
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair2_10_8
  have a13 := joinAt 10 3 13 rfl a10 spanM2S14N31Pair2_10_10
  have a18 := joinAt 13 5 18 rfl a13 spanM2S14N31Pair2_10_13
  have a22 := joinAt 18 4 22 rfl a18 spanM2S14N31Pair2_10_18
  have a26 := joinAt 22 4 26 rfl a22 spanM2S14N31Pair2_10_22
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair2_10_26
  exact (expandM2S14N31Pair2 10).trans a32

def pieceM2S14N31Pair2_11 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair2_11_0) partM2S14N31Pair2_11_4) partM2S14N31Pair2_11_12) partM2S14N31Pair2_11_20)

theorem eqM2S14N31Pair2_11 : chunkM2S14N31Pair2 11 = pieceM2S14N31Pair2_11 := by
  have a0 := startPack (subM2S14N31Pair2 11)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair2_11_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair2_11_4
  have a20 := joinAt 12 8 20 rfl a12 spanM2S14N31Pair2_11_12
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair2_11_20
  exact (expandM2S14N31Pair2 11).trans a32

def pieceM2S14N31Pair2_12 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_12_0) partM2S14N31Pair2_12_1) partM2S14N31Pair2_12_3) partM2S14N31Pair2_12_5) partM2S14N31Pair2_12_8) partM2S14N31Pair2_12_10) partM2S14N31Pair2_12_16) partM2S14N31Pair2_12_18) partM2S14N31Pair2_12_20) partM2S14N31Pair2_12_24)

theorem eqM2S14N31Pair2_12 : chunkM2S14N31Pair2 12 = pieceM2S14N31Pair2_12 := by
  have a0 := startPack (subM2S14N31Pair2 12)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair2_12_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair2_12_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair2_12_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair2_12_5
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair2_12_8
  have a16 := joinAt 10 6 16 rfl a10 spanM2S14N31Pair2_12_10
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair2_12_16
  have a20 := joinAt 18 2 20 rfl a18 spanM2S14N31Pair2_12_18
  have a24 := joinAt 20 4 24 rfl a20 spanM2S14N31Pair2_12_20
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair2_12_24
  exact (expandM2S14N31Pair2 12).trans a32

def pieceM2S14N31Pair2_13 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair2_13_0) partM2S14N31Pair2_13_4) partM2S14N31Pair2_13_12) partM2S14N31Pair2_13_20)

theorem eqM2S14N31Pair2_13 : chunkM2S14N31Pair2 13 = pieceM2S14N31Pair2_13 := by
  have a0 := startPack (subM2S14N31Pair2 13)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair2_13_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair2_13_4
  have a20 := joinAt 12 8 20 rfl a12 spanM2S14N31Pair2_13_12
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair2_13_20
  exact (expandM2S14N31Pair2 13).trans a32

def pieceM2S14N31Pair2_14 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair2_14_0) partM2S14N31Pair2_14_2) partM2S14N31Pair2_14_4) partM2S14N31Pair2_14_8) partM2S14N31Pair2_14_12) partM2S14N31Pair2_14_18) partM2S14N31Pair2_14_24)

theorem eqM2S14N31Pair2_14 : chunkM2S14N31Pair2 14 = pieceM2S14N31Pair2_14 := by
  have a0 := startPack (subM2S14N31Pair2 14)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair2_14_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair2_14_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair2_14_4
  have a12 := joinAt 8 4 12 rfl a8 spanM2S14N31Pair2_14_8
  have a18 := joinAt 12 6 18 rfl a12 spanM2S14N31Pair2_14_12
  have a24 := joinAt 18 6 24 rfl a18 spanM2S14N31Pair2_14_18
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair2_14_24
  exact (expandM2S14N31Pair2 14).trans a32

def pieceM2S14N31Pair2_15 : Packet := (plus blank partM2S14N31Pair2_15_0)

theorem eqM2S14N31Pair2_15 : chunkM2S14N31Pair2 15 = pieceM2S14N31Pair2_15 := by
  have a0 := startPack (subM2S14N31Pair2 15)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair2_15_0
  exact (expandM2S14N31Pair2 15).trans a32

def allM2S14N31Pair2 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Pair2_0) pieceM2S14N31Pair2_1) pieceM2S14N31Pair2_2) pieceM2S14N31Pair2_3) pieceM2S14N31Pair2_4) pieceM2S14N31Pair2_5) pieceM2S14N31Pair2_6) pieceM2S14N31Pair2_7) pieceM2S14N31Pair2_8) pieceM2S14N31Pair2_9) pieceM2S14N31Pair2_10) pieceM2S14N31Pair2_11) pieceM2S14N31Pair2_12) pieceM2S14N31Pair2_13) pieceM2S14N31Pair2_14) pieceM2S14N31Pair2_15)

theorem paidM2S14N31Pair2 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Pair2 := by
  have eq : combine chunkM2S14N31Pair2 16 = allM2S14N31Pair2 := by
    have a0 := startPack chunkM2S14N31Pair2
    have a1 := growAt 0 1 rfl a0 eqM2S14N31Pair2_0
    have a2 := growAt 1 2 rfl a1 eqM2S14N31Pair2_1
    have a3 := growAt 2 3 rfl a2 eqM2S14N31Pair2_2
    have a4 := growAt 3 4 rfl a3 eqM2S14N31Pair2_3
    have a5 := growAt 4 5 rfl a4 eqM2S14N31Pair2_4
    have a6 := growAt 5 6 rfl a5 eqM2S14N31Pair2_5
    have a7 := growAt 6 7 rfl a6 eqM2S14N31Pair2_6
    have a8 := growAt 7 8 rfl a7 eqM2S14N31Pair2_7
    have a9 := growAt 8 9 rfl a8 eqM2S14N31Pair2_8
    have a10 := growAt 9 10 rfl a9 eqM2S14N31Pair2_9
    have a11 := growAt 10 11 rfl a10 eqM2S14N31Pair2_10
    have a12 := growAt 11 12 rfl a11 eqM2S14N31Pair2_11
    have a13 := growAt 12 13 rfl a12 eqM2S14N31Pair2_12
    have a14 := growAt 13 14 rfl a13 eqM2S14N31Pair2_13
    have a15 := growAt 14 15 rfl a14 eqM2S14N31Pair2_14
    have a16 := growAt 15 16 rfl a15 eqM2S14N31Pair2_15
    exact a16
  rw [←eq]
  exact pairs_ok h (by decide) (by decide) V2_4 V2_5 V2_6 V2_7 (i:=2) (by decide) rowM2S14N31Pair2

end BookExtension.Flags
