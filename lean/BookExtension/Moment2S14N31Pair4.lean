import BookExtension.Intervals
import BookExtension.Moment2S14N31Pair4Part0
import BookExtension.Moment2S14N31Pair4Part1
import BookExtension.Moment2S14N31Pair4Part2
import BookExtension.Moment2S14N31Pair4Part3
import BookExtension.Moment2S14N31Pair4Part4
import BookExtension.Moment2S14N31Pair4Part5
import BookExtension.Moment2S14N31Pair4Part6
import BookExtension.Moment2S14N31Pair4Part7
import BookExtension.Moment2S14N31Pair4Part8
import BookExtension.Moment2S14N31Pair4Part9
import BookExtension.Moment2S14N31Pair4Part10
import BookExtension.Moment2S14N31Pair4Part11
import BookExtension.Moment2S14N31Pair4Part12
import BookExtension.Moment2S14N31Pair4Part13
import BookExtension.Moment2S14N31Pair4Part14
import BookExtension.Moment2S14N31Pair4Part15
import BookExtension.Moment2S14N31Pair4Part16
import BookExtension.Moment2S14N31Pair4Part17
import BookExtension.Moment2S14N31Pair4Part18
import BookExtension.Moment2S14N31Pair4Part19
import BookExtension.Moment2S14N31Pair4Part20
import BookExtension.Moment2S14N31Pair4Part21
import BookExtension.Moment2S14N31Pair4Part22
import BookExtension.Moment2S14N31Pair4Part23
import BookExtension.Moment2S14N31Pair4Part24
import BookExtension.Moment2S14N31Pair4Part25
import BookExtension.Moment2S14N31Pair4Part26
import BookExtension.Moment2S14N31Pair4Part27
import BookExtension.Moment2S14N31Pair4Part28
import BookExtension.Moment2S14N31Pair4Part29
import BookExtension.Moment2S14N31Pair4Part30
import BookExtension.Moment2S14N31Pair4Part31
import BookExtension.Moment2S14N31Pair4Part32
import BookExtension.Moment2S14N31Pair4Part33
import BookExtension.Moment2S14N31Pair4Part34
import BookExtension.Moment2S14N31Pair4Part35
import BookExtension.Moment2S14N31Pair4Part36
import BookExtension.Moment2S14N31Pair4Part37
import BookExtension.Moment2S14N31Pair4Part38
import BookExtension.Moment2S14N31Pair4Part39
import BookExtension.Moment2S14N31Pair4Part40
import BookExtension.Moment2S14N31Pair4Part41
import BookExtension.Moment2S14N31Pair4Part42
import BookExtension.Moment2S14N31Pair4Part43
import BookExtension.Moment2S14N31Pair4Part44
import BookExtension.Moment2S14N31Pair4Part45
import BookExtension.Moment2S14N31Pair4Part46
import BookExtension.Moment2S14N31Pair4Part47
import BookExtension.Moment2S14N31Pair4Part48
import BookExtension.Moment2S14N31Pair4Part49
import BookExtension.Moment2S14N31Pair4Part50
import BookExtension.Moment2S14N31Pair4Part51
import BookExtension.Moment2S14N31Pair4Part52
import BookExtension.Moment2S14N31Pair4Part53
import BookExtension.Moment2S14N31Pair4Part54
import BookExtension.Moment2S14N31Pair4Part55
import BookExtension.Moment2S14N31Pair4Part56
import BookExtension.Moment2S14N31Pair4Part57
import BookExtension.Moment2S14N31Pair4Part58
import BookExtension.Moment2S14N31Pair4Part59
import BookExtension.Moment2S14N31Pair4Part60
import BookExtension.Moment2S14N31Pair4Part61
import BookExtension.Moment2S14N31Pair4Part62
import BookExtension.Moment2S14N31Pair4Part63
import BookExtension.Moment2S14N31Pair4Part64
import BookExtension.Moment2S14N31Pair4Part65
import BookExtension.Moment2S14N31Pair4Part66
import BookExtension.Moment2S14N31Pair4Part67
import BookExtension.Moment2S14N31Pair4Part68
import BookExtension.Moment2S14N31Pair4Part69
import BookExtension.Moment2S14N31Pair4Part70
import BookExtension.Moment2S14N31Pair4Part71
import BookExtension.Moment2S14N31Pair4Part72
import BookExtension.Moment2S14N31Pair4Part73
import BookExtension.Moment2S14N31Pair4Part74
import BookExtension.Moment2S14N31Pair4Part75
import BookExtension.Moment2S14N31Pair4Part76
import BookExtension.Moment2S14N31Pair4Part77
import BookExtension.Moment2S14N31Pair4Part78
import BookExtension.Moment2S14N31Pair4Part79
import BookExtension.Moment2S14N31Pair4Part80
import BookExtension.Moment2S14N31Pair4Part81
import BookExtension.Moment2S14N31Pair4Part82
import BookExtension.Moment2S14N31Pair4Part83
import BookExtension.Moment2S14N31Pair4Part84
import BookExtension.Moment2S14N31Pair4Part85
import BookExtension.Moment2S14N31Pair4Part86
import BookExtension.Moment2S14N31Pair4Part87
import BookExtension.Moment2S14N31Pair4Part88
import BookExtension.Moment2S14N31Pair4Part89
import BookExtension.Moment2S14N31Pair4Part90
import BookExtension.Moment2S14N31Pair4Part91
import BookExtension.Moment2S14N31Pair4Part92
import BookExtension.Moment2S14N31Pair4Part93
import BookExtension.Moment2S14N31Pair4Part94
import BookExtension.Moment2S14N31Pair4Part95
import BookExtension.Moment2S14N31Pair4Part96
import BookExtension.Moment2S14N31Pair4Part97
import BookExtension.Moment2S14N31Pair4Part98
import BookExtension.Moment2S14N31Pair4Part99
import BookExtension.Moment2S14N31Pair4Part100
import BookExtension.Moment2S14N31Pair4Part101
import BookExtension.Moment2S14N31Pair4Part102
import BookExtension.Moment2S14N31Pair4Part103

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

private theorem expandM2S14N31Pair4 (i : ℕ) :
    chunkM2S14N31Pair4 i = combine (subM2S14N31Pair4 i) 32 := by
  unfold chunkM2S14N31Pair4 fourthGroup subM2S14N31Pair4
  rw [show (2:ℕ)^(4+1) = 32 by decide]

def pieceM2S14N31Pair4_0 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair4_0_0) partM2S14N31Pair4_0_1) partM2S14N31Pair4_0_2) partM2S14N31Pair4_0_3) partM2S14N31Pair4_0_4) partM2S14N31Pair4_0_5) partM2S14N31Pair4_0_6) partM2S14N31Pair4_0_8) partM2S14N31Pair4_0_9) partM2S14N31Pair4_0_10) partM2S14N31Pair4_0_11) partM2S14N31Pair4_0_12) partM2S14N31Pair4_0_13) partM2S14N31Pair4_0_15) partM2S14N31Pair4_0_16) partM2S14N31Pair4_0_17) partM2S14N31Pair4_0_18) partM2S14N31Pair4_0_19) partM2S14N31Pair4_0_20) partM2S14N31Pair4_0_21) partM2S14N31Pair4_0_23) partM2S14N31Pair4_0_26) partM2S14N31Pair4_0_29)

theorem eqM2S14N31Pair4_0 : chunkM2S14N31Pair4 0 = pieceM2S14N31Pair4_0 := by
  have a0 := startPack (subM2S14N31Pair4 0)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair4_0_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair4_0_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair4_0_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair4_0_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair4_0_4
  have a6 := joinAt 5 1 6 rfl a5 spanM2S14N31Pair4_0_5
  have a8 := joinAt 6 2 8 rfl a6 spanM2S14N31Pair4_0_6
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair4_0_8
  have a10 := joinAt 9 1 10 rfl a9 spanM2S14N31Pair4_0_9
  have a11 := joinAt 10 1 11 rfl a10 spanM2S14N31Pair4_0_10
  have a12 := joinAt 11 1 12 rfl a11 spanM2S14N31Pair4_0_11
  have a13 := joinAt 12 1 13 rfl a12 spanM2S14N31Pair4_0_12
  have a15 := joinAt 13 2 15 rfl a13 spanM2S14N31Pair4_0_13
  have a16 := joinAt 15 1 16 rfl a15 spanM2S14N31Pair4_0_15
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair4_0_16
  have a18 := joinAt 17 1 18 rfl a17 spanM2S14N31Pair4_0_17
  have a19 := joinAt 18 1 19 rfl a18 spanM2S14N31Pair4_0_18
  have a20 := joinAt 19 1 20 rfl a19 spanM2S14N31Pair4_0_19
  have a21 := joinAt 20 1 21 rfl a20 spanM2S14N31Pair4_0_20
  have a23 := joinAt 21 2 23 rfl a21 spanM2S14N31Pair4_0_21
  have a26 := joinAt 23 3 26 rfl a23 spanM2S14N31Pair4_0_23
  have a29 := joinAt 26 3 29 rfl a26 spanM2S14N31Pair4_0_26
  have a32 := joinAt 29 3 32 rfl a29 spanM2S14N31Pair4_0_29
  exact (expandM2S14N31Pair4 0).trans a32

def pieceM2S14N31Pair4_1 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair4_1_0) partM2S14N31Pair4_1_1) partM2S14N31Pair4_1_2) partM2S14N31Pair4_1_3) partM2S14N31Pair4_1_4) partM2S14N31Pair4_1_5) partM2S14N31Pair4_1_8) partM2S14N31Pair4_1_9) partM2S14N31Pair4_1_10) partM2S14N31Pair4_1_12) partM2S14N31Pair4_1_13) partM2S14N31Pair4_1_16) partM2S14N31Pair4_1_17) partM2S14N31Pair4_1_18) partM2S14N31Pair4_1_20) partM2S14N31Pair4_1_21) partM2S14N31Pair4_1_24) partM2S14N31Pair4_1_28)

theorem eqM2S14N31Pair4_1 : chunkM2S14N31Pair4 1 = pieceM2S14N31Pair4_1 := by
  have a0 := startPack (subM2S14N31Pair4 1)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair4_1_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair4_1_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair4_1_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair4_1_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair4_1_4
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair4_1_5
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair4_1_8
  have a10 := joinAt 9 1 10 rfl a9 spanM2S14N31Pair4_1_9
  have a12 := joinAt 10 2 12 rfl a10 spanM2S14N31Pair4_1_10
  have a13 := joinAt 12 1 13 rfl a12 spanM2S14N31Pair4_1_12
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair4_1_13
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair4_1_16
  have a18 := joinAt 17 1 18 rfl a17 spanM2S14N31Pair4_1_17
  have a20 := joinAt 18 2 20 rfl a18 spanM2S14N31Pair4_1_18
  have a21 := joinAt 20 1 21 rfl a20 spanM2S14N31Pair4_1_20
  have a24 := joinAt 21 3 24 rfl a21 spanM2S14N31Pair4_1_21
  have a28 := joinAt 24 4 28 rfl a24 spanM2S14N31Pair4_1_24
  have a32 := joinAt 28 4 32 rfl a28 spanM2S14N31Pair4_1_28
  exact (expandM2S14N31Pair4 1).trans a32

def pieceM2S14N31Pair4_2 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair4_2_0) partM2S14N31Pair4_2_1) partM2S14N31Pair4_2_2) partM2S14N31Pair4_2_3) partM2S14N31Pair4_2_4) partM2S14N31Pair4_2_5) partM2S14N31Pair4_2_8) partM2S14N31Pair4_2_9) partM2S14N31Pair4_2_10) partM2S14N31Pair4_2_11) partM2S14N31Pair4_2_13) partM2S14N31Pair4_2_16) partM2S14N31Pair4_2_17) partM2S14N31Pair4_2_18) partM2S14N31Pair4_2_19) partM2S14N31Pair4_2_21) partM2S14N31Pair4_2_25) partM2S14N31Pair4_2_29)

theorem eqM2S14N31Pair4_2 : chunkM2S14N31Pair4 2 = pieceM2S14N31Pair4_2 := by
  have a0 := startPack (subM2S14N31Pair4 2)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair4_2_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair4_2_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair4_2_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair4_2_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair4_2_4
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair4_2_5
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair4_2_8
  have a10 := joinAt 9 1 10 rfl a9 spanM2S14N31Pair4_2_9
  have a11 := joinAt 10 1 11 rfl a10 spanM2S14N31Pair4_2_10
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair4_2_11
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair4_2_13
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair4_2_16
  have a18 := joinAt 17 1 18 rfl a17 spanM2S14N31Pair4_2_17
  have a19 := joinAt 18 1 19 rfl a18 spanM2S14N31Pair4_2_18
  have a21 := joinAt 19 2 21 rfl a19 spanM2S14N31Pair4_2_19
  have a25 := joinAt 21 4 25 rfl a21 spanM2S14N31Pair4_2_21
  have a29 := joinAt 25 4 29 rfl a25 spanM2S14N31Pair4_2_25
  have a32 := joinAt 29 3 32 rfl a29 spanM2S14N31Pair4_2_29
  exact (expandM2S14N31Pair4 2).trans a32

def pieceM2S14N31Pair4_3 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair4_3_0) partM2S14N31Pair4_3_2) partM2S14N31Pair4_3_9) partM2S14N31Pair4_3_16) partM2S14N31Pair4_3_20)

theorem eqM2S14N31Pair4_3 : chunkM2S14N31Pair4 3 = pieceM2S14N31Pair4_3 := by
  have a0 := startPack (subM2S14N31Pair4 3)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair4_3_0
  have a9 := joinAt 2 7 9 rfl a2 spanM2S14N31Pair4_3_2
  have a16 := joinAt 9 7 16 rfl a9 spanM2S14N31Pair4_3_9
  have a20 := joinAt 16 4 20 rfl a16 spanM2S14N31Pair4_3_16
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair4_3_20
  exact (expandM2S14N31Pair4 3).trans a32

def pieceM2S14N31Pair4_4 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair4_4_0) partM2S14N31Pair4_4_1) partM2S14N31Pair4_4_2) partM2S14N31Pair4_4_3) partM2S14N31Pair4_4_4) partM2S14N31Pair4_4_5) partM2S14N31Pair4_4_7) partM2S14N31Pair4_4_9) partM2S14N31Pair4_4_11) partM2S14N31Pair4_4_13) partM2S14N31Pair4_4_16) partM2S14N31Pair4_4_17) partM2S14N31Pair4_4_18) partM2S14N31Pair4_4_19) partM2S14N31Pair4_4_20) partM2S14N31Pair4_4_21) partM2S14N31Pair4_4_24) partM2S14N31Pair4_4_30)

theorem eqM2S14N31Pair4_4 : chunkM2S14N31Pair4 4 = pieceM2S14N31Pair4_4 := by
  have a0 := startPack (subM2S14N31Pair4 4)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair4_4_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair4_4_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair4_4_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair4_4_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair4_4_4
  have a7 := joinAt 5 2 7 rfl a5 spanM2S14N31Pair4_4_5
  have a9 := joinAt 7 2 9 rfl a7 spanM2S14N31Pair4_4_7
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair4_4_9
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair4_4_11
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair4_4_13
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair4_4_16
  have a18 := joinAt 17 1 18 rfl a17 spanM2S14N31Pair4_4_17
  have a19 := joinAt 18 1 19 rfl a18 spanM2S14N31Pair4_4_18
  have a20 := joinAt 19 1 20 rfl a19 spanM2S14N31Pair4_4_19
  have a21 := joinAt 20 1 21 rfl a20 spanM2S14N31Pair4_4_20
  have a24 := joinAt 21 3 24 rfl a21 spanM2S14N31Pair4_4_21
  have a30 := joinAt 24 6 30 rfl a24 spanM2S14N31Pair4_4_24
  have a32 := joinAt 30 2 32 rfl a30 spanM2S14N31Pair4_4_30
  exact (expandM2S14N31Pair4 4).trans a32

def pieceM2S14N31Pair4_5 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair4_5_0) partM2S14N31Pair4_5_1) partM2S14N31Pair4_5_2) partM2S14N31Pair4_5_4) partM2S14N31Pair4_5_5) partM2S14N31Pair4_5_8) partM2S14N31Pair4_5_10) partM2S14N31Pair4_5_13) partM2S14N31Pair4_5_16) partM2S14N31Pair4_5_17) partM2S14N31Pair4_5_19) partM2S14N31Pair4_5_21) partM2S14N31Pair4_5_26)

theorem eqM2S14N31Pair4_5 : chunkM2S14N31Pair4 5 = pieceM2S14N31Pair4_5 := by
  have a0 := startPack (subM2S14N31Pair4 5)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair4_5_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair4_5_1
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair4_5_2
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair4_5_4
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair4_5_5
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair4_5_8
  have a13 := joinAt 10 3 13 rfl a10 spanM2S14N31Pair4_5_10
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair4_5_13
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair4_5_16
  have a19 := joinAt 17 2 19 rfl a17 spanM2S14N31Pair4_5_17
  have a21 := joinAt 19 2 21 rfl a19 spanM2S14N31Pair4_5_19
  have a26 := joinAt 21 5 26 rfl a21 spanM2S14N31Pair4_5_21
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair4_5_26
  exact (expandM2S14N31Pair4 5).trans a32

def pieceM2S14N31Pair4_6 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair4_6_0) partM2S14N31Pair4_6_1) partM2S14N31Pair4_6_2) partM2S14N31Pair4_6_3) partM2S14N31Pair4_6_5) partM2S14N31Pair4_6_8) partM2S14N31Pair4_6_10) partM2S14N31Pair4_6_12) partM2S14N31Pair4_6_16) partM2S14N31Pair4_6_17) partM2S14N31Pair4_6_19) partM2S14N31Pair4_6_21) partM2S14N31Pair4_6_28)

theorem eqM2S14N31Pair4_6 : chunkM2S14N31Pair4 6 = pieceM2S14N31Pair4_6 := by
  have a0 := startPack (subM2S14N31Pair4 6)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair4_6_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair4_6_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair4_6_2
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair4_6_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair4_6_5
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair4_6_8
  have a12 := joinAt 10 2 12 rfl a10 spanM2S14N31Pair4_6_10
  have a16 := joinAt 12 4 16 rfl a12 spanM2S14N31Pair4_6_12
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair4_6_16
  have a19 := joinAt 17 2 19 rfl a17 spanM2S14N31Pair4_6_17
  have a21 := joinAt 19 2 21 rfl a19 spanM2S14N31Pair4_6_19
  have a28 := joinAt 21 7 28 rfl a21 spanM2S14N31Pair4_6_21
  have a32 := joinAt 28 4 32 rfl a28 spanM2S14N31Pair4_6_28
  exact (expandM2S14N31Pair4 6).trans a32

def pieceM2S14N31Pair4_7 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair4_7_0) partM2S14N31Pair4_7_4) partM2S14N31Pair4_7_12) partM2S14N31Pair4_7_20)

theorem eqM2S14N31Pair4_7 : chunkM2S14N31Pair4 7 = pieceM2S14N31Pair4_7 := by
  have a0 := startPack (subM2S14N31Pair4 7)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair4_7_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair4_7_4
  have a20 := joinAt 12 8 20 rfl a12 spanM2S14N31Pair4_7_12
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair4_7_20
  exact (expandM2S14N31Pair4 7).trans a32

def pieceM2S14N31Pair4_8 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair4_8_0) partM2S14N31Pair4_8_1) partM2S14N31Pair4_8_2) partM2S14N31Pair4_8_3) partM2S14N31Pair4_8_4) partM2S14N31Pair4_8_5) partM2S14N31Pair4_8_7) partM2S14N31Pair4_8_8) partM2S14N31Pair4_8_9) partM2S14N31Pair4_8_10) partM2S14N31Pair4_8_11) partM2S14N31Pair4_8_12) partM2S14N31Pair4_8_13) partM2S14N31Pair4_8_16) partM2S14N31Pair4_8_17) partM2S14N31Pair4_8_19) partM2S14N31Pair4_8_21) partM2S14N31Pair4_8_24) partM2S14N31Pair4_8_30)

theorem eqM2S14N31Pair4_8 : chunkM2S14N31Pair4 8 = pieceM2S14N31Pair4_8 := by
  have a0 := startPack (subM2S14N31Pair4 8)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair4_8_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair4_8_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair4_8_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair4_8_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair4_8_4
  have a7 := joinAt 5 2 7 rfl a5 spanM2S14N31Pair4_8_5
  have a8 := joinAt 7 1 8 rfl a7 spanM2S14N31Pair4_8_7
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair4_8_8
  have a10 := joinAt 9 1 10 rfl a9 spanM2S14N31Pair4_8_9
  have a11 := joinAt 10 1 11 rfl a10 spanM2S14N31Pair4_8_10
  have a12 := joinAt 11 1 12 rfl a11 spanM2S14N31Pair4_8_11
  have a13 := joinAt 12 1 13 rfl a12 spanM2S14N31Pair4_8_12
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair4_8_13
  have a17 := joinAt 16 1 17 rfl a16 spanM2S14N31Pair4_8_16
  have a19 := joinAt 17 2 19 rfl a17 spanM2S14N31Pair4_8_17
  have a21 := joinAt 19 2 21 rfl a19 spanM2S14N31Pair4_8_19
  have a24 := joinAt 21 3 24 rfl a21 spanM2S14N31Pair4_8_21
  have a30 := joinAt 24 6 30 rfl a24 spanM2S14N31Pair4_8_24
  have a32 := joinAt 30 2 32 rfl a30 spanM2S14N31Pair4_8_30
  exact (expandM2S14N31Pair4 8).trans a32

def pieceM2S14N31Pair4_9 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair4_9_0) partM2S14N31Pair4_9_1) partM2S14N31Pair4_9_2) partM2S14N31Pair4_9_4) partM2S14N31Pair4_9_5) partM2S14N31Pair4_9_8) partM2S14N31Pair4_9_9) partM2S14N31Pair4_9_11) partM2S14N31Pair4_9_13) partM2S14N31Pair4_9_16) partM2S14N31Pair4_9_18) partM2S14N31Pair4_9_21) partM2S14N31Pair4_9_28)

theorem eqM2S14N31Pair4_9 : chunkM2S14N31Pair4 9 = pieceM2S14N31Pair4_9 := by
  have a0 := startPack (subM2S14N31Pair4 9)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair4_9_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair4_9_1
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair4_9_2
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair4_9_4
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair4_9_5
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair4_9_8
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair4_9_9
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair4_9_11
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair4_9_13
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair4_9_16
  have a21 := joinAt 18 3 21 rfl a18 spanM2S14N31Pair4_9_18
  have a28 := joinAt 21 7 28 rfl a21 spanM2S14N31Pair4_9_21
  have a32 := joinAt 28 4 32 rfl a28 spanM2S14N31Pair4_9_28
  exact (expandM2S14N31Pair4 9).trans a32

def pieceM2S14N31Pair4_10 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair4_10_0) partM2S14N31Pair4_10_1) partM2S14N31Pair4_10_2) partM2S14N31Pair4_10_3) partM2S14N31Pair4_10_5) partM2S14N31Pair4_10_8) partM2S14N31Pair4_10_9) partM2S14N31Pair4_10_11) partM2S14N31Pair4_10_13) partM2S14N31Pair4_10_16) partM2S14N31Pair4_10_18) partM2S14N31Pair4_10_20) partM2S14N31Pair4_10_26)

theorem eqM2S14N31Pair4_10 : chunkM2S14N31Pair4 10 = pieceM2S14N31Pair4_10 := by
  have a0 := startPack (subM2S14N31Pair4 10)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair4_10_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair4_10_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair4_10_2
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair4_10_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair4_10_5
  have a9 := joinAt 8 1 9 rfl a8 spanM2S14N31Pair4_10_8
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair4_10_9
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair4_10_11
  have a16 := joinAt 13 3 16 rfl a13 spanM2S14N31Pair4_10_13
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair4_10_16
  have a20 := joinAt 18 2 20 rfl a18 spanM2S14N31Pair4_10_18
  have a26 := joinAt 20 6 26 rfl a20 spanM2S14N31Pair4_10_20
  have a32 := joinAt 26 6 32 rfl a26 spanM2S14N31Pair4_10_26
  exact (expandM2S14N31Pair4 10).trans a32

def pieceM2S14N31Pair4_11 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair4_11_0) partM2S14N31Pair4_11_4) partM2S14N31Pair4_11_10) partM2S14N31Pair4_11_18)

theorem eqM2S14N31Pair4_11 : chunkM2S14N31Pair4 11 = pieceM2S14N31Pair4_11 := by
  have a0 := startPack (subM2S14N31Pair4 11)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair4_11_0
  have a10 := joinAt 4 6 10 rfl a4 spanM2S14N31Pair4_11_4
  have a18 := joinAt 10 8 18 rfl a10 spanM2S14N31Pair4_11_10
  have a32 := joinAt 18 14 32 rfl a18 spanM2S14N31Pair4_11_18
  exact (expandM2S14N31Pair4 11).trans a32

def pieceM2S14N31Pair4_12 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair4_12_0) partM2S14N31Pair4_12_3) partM2S14N31Pair4_12_8) partM2S14N31Pair4_12_16)

theorem eqM2S14N31Pair4_12 : chunkM2S14N31Pair4 12 = pieceM2S14N31Pair4_12 := by
  have a0 := startPack (subM2S14N31Pair4 12)
  have a3 := joinAt 0 3 3 rfl a0 spanM2S14N31Pair4_12_0
  have a8 := joinAt 3 5 8 rfl a3 spanM2S14N31Pair4_12_3
  have a16 := joinAt 8 8 16 rfl a8 spanM2S14N31Pair4_12_8
  have a32 := joinAt 16 16 32 rfl a16 spanM2S14N31Pair4_12_16
  exact (expandM2S14N31Pair4 12).trans a32

def pieceM2S14N31Pair4_13 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair4_13_0) partM2S14N31Pair4_13_4) partM2S14N31Pair4_13_10) partM2S14N31Pair4_13_18)

theorem eqM2S14N31Pair4_13 : chunkM2S14N31Pair4 13 = pieceM2S14N31Pair4_13 := by
  have a0 := startPack (subM2S14N31Pair4 13)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair4_13_0
  have a10 := joinAt 4 6 10 rfl a4 spanM2S14N31Pair4_13_4
  have a18 := joinAt 10 8 18 rfl a10 spanM2S14N31Pair4_13_10
  have a32 := joinAt 18 14 32 rfl a18 spanM2S14N31Pair4_13_18
  exact (expandM2S14N31Pair4 13).trans a32

def pieceM2S14N31Pair4_14 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair4_14_0) partM2S14N31Pair4_14_3) partM2S14N31Pair4_14_8) partM2S14N31Pair4_14_16)

theorem eqM2S14N31Pair4_14 : chunkM2S14N31Pair4 14 = pieceM2S14N31Pair4_14 := by
  have a0 := startPack (subM2S14N31Pair4 14)
  have a3 := joinAt 0 3 3 rfl a0 spanM2S14N31Pair4_14_0
  have a8 := joinAt 3 5 8 rfl a3 spanM2S14N31Pair4_14_3
  have a16 := joinAt 8 8 16 rfl a8 spanM2S14N31Pair4_14_8
  have a32 := joinAt 16 16 32 rfl a16 spanM2S14N31Pair4_14_16
  exact (expandM2S14N31Pair4 14).trans a32

def pieceM2S14N31Pair4_15 : Packet := (plus (plus blank partM2S14N31Pair4_15_0) partM2S14N31Pair4_15_12)

theorem eqM2S14N31Pair4_15 : chunkM2S14N31Pair4 15 = pieceM2S14N31Pair4_15 := by
  have a0 := startPack (subM2S14N31Pair4 15)
  have a12 := joinAt 0 12 12 rfl a0 spanM2S14N31Pair4_15_0
  have a32 := joinAt 12 20 32 rfl a12 spanM2S14N31Pair4_15_12
  exact (expandM2S14N31Pair4 15).trans a32

def allM2S14N31Pair4 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Pair4_0) pieceM2S14N31Pair4_1) pieceM2S14N31Pair4_2) pieceM2S14N31Pair4_3) pieceM2S14N31Pair4_4) pieceM2S14N31Pair4_5) pieceM2S14N31Pair4_6) pieceM2S14N31Pair4_7) pieceM2S14N31Pair4_8) pieceM2S14N31Pair4_9) pieceM2S14N31Pair4_10) pieceM2S14N31Pair4_11) pieceM2S14N31Pair4_12) pieceM2S14N31Pair4_13) pieceM2S14N31Pair4_14) pieceM2S14N31Pair4_15)

theorem paidM2S14N31Pair4 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Pair4 := by
  have eq : combine chunkM2S14N31Pair4 16 = allM2S14N31Pair4 := by
    have a0 := startPack chunkM2S14N31Pair4
    have a1 := growAt 0 1 rfl a0 eqM2S14N31Pair4_0
    have a2 := growAt 1 2 rfl a1 eqM2S14N31Pair4_1
    have a3 := growAt 2 3 rfl a2 eqM2S14N31Pair4_2
    have a4 := growAt 3 4 rfl a3 eqM2S14N31Pair4_3
    have a5 := growAt 4 5 rfl a4 eqM2S14N31Pair4_4
    have a6 := growAt 5 6 rfl a5 eqM2S14N31Pair4_5
    have a7 := growAt 6 7 rfl a6 eqM2S14N31Pair4_6
    have a8 := growAt 7 8 rfl a7 eqM2S14N31Pair4_7
    have a9 := growAt 8 9 rfl a8 eqM2S14N31Pair4_8
    have a10 := growAt 9 10 rfl a9 eqM2S14N31Pair4_9
    have a11 := growAt 10 11 rfl a10 eqM2S14N31Pair4_10
    have a12 := growAt 11 12 rfl a11 eqM2S14N31Pair4_11
    have a13 := growAt 12 13 rfl a12 eqM2S14N31Pair4_12
    have a14 := growAt 13 14 rfl a13 eqM2S14N31Pair4_13
    have a15 := growAt 14 15 rfl a14 eqM2S14N31Pair4_14
    have a16 := growAt 15 16 rfl a15 eqM2S14N31Pair4_15
    exact a16
  rw [←eq]
  exact pairs_ok h (by decide) (by decide) V2_4 V2_5 V2_6 V2_7 (i:=4) (by decide) rowM2S14N31Pair4

end BookExtension.Flags
