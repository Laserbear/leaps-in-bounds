import BookExtension.Intervals
import BookExtension.Moment2S14N31Pair3Part0
import BookExtension.Moment2S14N31Pair3Part1
import BookExtension.Moment2S14N31Pair3Part2
import BookExtension.Moment2S14N31Pair3Part3
import BookExtension.Moment2S14N31Pair3Part4
import BookExtension.Moment2S14N31Pair3Part5
import BookExtension.Moment2S14N31Pair3Part6
import BookExtension.Moment2S14N31Pair3Part7
import BookExtension.Moment2S14N31Pair3Part8
import BookExtension.Moment2S14N31Pair3Part9
import BookExtension.Moment2S14N31Pair3Part10
import BookExtension.Moment2S14N31Pair3Part11
import BookExtension.Moment2S14N31Pair3Part12
import BookExtension.Moment2S14N31Pair3Part13
import BookExtension.Moment2S14N31Pair3Part14
import BookExtension.Moment2S14N31Pair3Part15
import BookExtension.Moment2S14N31Pair3Part16
import BookExtension.Moment2S14N31Pair3Part17
import BookExtension.Moment2S14N31Pair3Part18
import BookExtension.Moment2S14N31Pair3Part19
import BookExtension.Moment2S14N31Pair3Part20
import BookExtension.Moment2S14N31Pair3Part21
import BookExtension.Moment2S14N31Pair3Part22
import BookExtension.Moment2S14N31Pair3Part23
import BookExtension.Moment2S14N31Pair3Part24
import BookExtension.Moment2S14N31Pair3Part25
import BookExtension.Moment2S14N31Pair3Part26
import BookExtension.Moment2S14N31Pair3Part27
import BookExtension.Moment2S14N31Pair3Part28
import BookExtension.Moment2S14N31Pair3Part29
import BookExtension.Moment2S14N31Pair3Part30
import BookExtension.Moment2S14N31Pair3Part31
import BookExtension.Moment2S14N31Pair3Part32
import BookExtension.Moment2S14N31Pair3Part33
import BookExtension.Moment2S14N31Pair3Part34
import BookExtension.Moment2S14N31Pair3Part35
import BookExtension.Moment2S14N31Pair3Part36
import BookExtension.Moment2S14N31Pair3Part37
import BookExtension.Moment2S14N31Pair3Part38
import BookExtension.Moment2S14N31Pair3Part39
import BookExtension.Moment2S14N31Pair3Part40
import BookExtension.Moment2S14N31Pair3Part41
import BookExtension.Moment2S14N31Pair3Part42
import BookExtension.Moment2S14N31Pair3Part43
import BookExtension.Moment2S14N31Pair3Part44
import BookExtension.Moment2S14N31Pair3Part45
import BookExtension.Moment2S14N31Pair3Part46
import BookExtension.Moment2S14N31Pair3Part47
import BookExtension.Moment2S14N31Pair3Part48
import BookExtension.Moment2S14N31Pair3Part49
import BookExtension.Moment2S14N31Pair3Part50
import BookExtension.Moment2S14N31Pair3Part51
import BookExtension.Moment2S14N31Pair3Part52
import BookExtension.Moment2S14N31Pair3Part53
import BookExtension.Moment2S14N31Pair3Part54
import BookExtension.Moment2S14N31Pair3Part55
import BookExtension.Moment2S14N31Pair3Part56
import BookExtension.Moment2S14N31Pair3Part57
import BookExtension.Moment2S14N31Pair3Part58
import BookExtension.Moment2S14N31Pair3Part59
import BookExtension.Moment2S14N31Pair3Part60
import BookExtension.Moment2S14N31Pair3Part61
import BookExtension.Moment2S14N31Pair3Part62
import BookExtension.Moment2S14N31Pair3Part63

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

private theorem expandM2S14N31Pair3 (i : ℕ) :
    chunkM2S14N31Pair3 i = combine (subM2S14N31Pair3 i) 32 := by
  unfold chunkM2S14N31Pair3 fourthGroup subM2S14N31Pair3
  rw [show (2:ℕ)^(4+1) = 32 by decide]

def pieceM2S14N31Pair3_0 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair3_0_0) partM2S14N31Pair3_0_1) partM2S14N31Pair3_0_2) partM2S14N31Pair3_0_3) partM2S14N31Pair3_0_4) partM2S14N31Pair3_0_5) partM2S14N31Pair3_0_7) partM2S14N31Pair3_0_9) partM2S14N31Pair3_0_11) partM2S14N31Pair3_0_13) partM2S14N31Pair3_0_17) partM2S14N31Pair3_0_19) partM2S14N31Pair3_0_21) partM2S14N31Pair3_0_25) partM2S14N31Pair3_0_29)

theorem eqM2S14N31Pair3_0 : chunkM2S14N31Pair3 0 = pieceM2S14N31Pair3_0 := by
  have a0 := startPack (subM2S14N31Pair3 0)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair3_0_0
  have a2 := joinAt 1 1 2 rfl a1 spanM2S14N31Pair3_0_1
  have a3 := joinAt 2 1 3 rfl a2 spanM2S14N31Pair3_0_2
  have a4 := joinAt 3 1 4 rfl a3 spanM2S14N31Pair3_0_3
  have a5 := joinAt 4 1 5 rfl a4 spanM2S14N31Pair3_0_4
  have a7 := joinAt 5 2 7 rfl a5 spanM2S14N31Pair3_0_5
  have a9 := joinAt 7 2 9 rfl a7 spanM2S14N31Pair3_0_7
  have a11 := joinAt 9 2 11 rfl a9 spanM2S14N31Pair3_0_9
  have a13 := joinAt 11 2 13 rfl a11 spanM2S14N31Pair3_0_11
  have a17 := joinAt 13 4 17 rfl a13 spanM2S14N31Pair3_0_13
  have a19 := joinAt 17 2 19 rfl a17 spanM2S14N31Pair3_0_17
  have a21 := joinAt 19 2 21 rfl a19 spanM2S14N31Pair3_0_19
  have a25 := joinAt 21 4 25 rfl a21 spanM2S14N31Pair3_0_21
  have a29 := joinAt 25 4 29 rfl a25 spanM2S14N31Pair3_0_25
  have a32 := joinAt 29 3 32 rfl a29 spanM2S14N31Pair3_0_29
  exact (expandM2S14N31Pair3 0).trans a32

def pieceM2S14N31Pair3_1 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair3_1_0) partM2S14N31Pair3_1_1) partM2S14N31Pair3_1_3) partM2S14N31Pair3_1_5) partM2S14N31Pair3_1_8) partM2S14N31Pair3_1_10) partM2S14N31Pair3_1_16) partM2S14N31Pair3_1_18) partM2S14N31Pair3_1_24) partM2S14N31Pair3_1_29)

theorem eqM2S14N31Pair3_1 : chunkM2S14N31Pair3 1 = pieceM2S14N31Pair3_1 := by
  have a0 := startPack (subM2S14N31Pair3 1)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair3_1_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair3_1_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair3_1_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair3_1_5
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair3_1_8
  have a16 := joinAt 10 6 16 rfl a10 spanM2S14N31Pair3_1_10
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair3_1_16
  have a24 := joinAt 18 6 24 rfl a18 spanM2S14N31Pair3_1_18
  have a29 := joinAt 24 5 29 rfl a24 spanM2S14N31Pair3_1_24
  have a32 := joinAt 29 3 32 rfl a29 spanM2S14N31Pair3_1_29
  exact (expandM2S14N31Pair3 1).trans a32

def pieceM2S14N31Pair3_2 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair3_2_0) partM2S14N31Pair3_2_1) partM2S14N31Pair3_2_3) partM2S14N31Pair3_2_5) partM2S14N31Pair3_2_8) partM2S14N31Pair3_2_10) partM2S14N31Pair3_2_13) partM2S14N31Pair3_2_17) partM2S14N31Pair3_2_20) partM2S14N31Pair3_2_25)

theorem eqM2S14N31Pair3_2 : chunkM2S14N31Pair3 2 = pieceM2S14N31Pair3_2 := by
  have a0 := startPack (subM2S14N31Pair3 2)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair3_2_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair3_2_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair3_2_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair3_2_5
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair3_2_8
  have a13 := joinAt 10 3 13 rfl a10 spanM2S14N31Pair3_2_10
  have a17 := joinAt 13 4 17 rfl a13 spanM2S14N31Pair3_2_13
  have a20 := joinAt 17 3 20 rfl a17 spanM2S14N31Pair3_2_17
  have a25 := joinAt 20 5 25 rfl a20 spanM2S14N31Pair3_2_20
  have a32 := joinAt 25 7 32 rfl a25 spanM2S14N31Pair3_2_25
  exact (expandM2S14N31Pair3 2).trans a32

def pieceM2S14N31Pair3_3 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair3_3_0) partM2S14N31Pair3_3_4) partM2S14N31Pair3_3_12) partM2S14N31Pair3_3_20)

theorem eqM2S14N31Pair3_3 : chunkM2S14N31Pair3 3 = pieceM2S14N31Pair3_3 := by
  have a0 := startPack (subM2S14N31Pair3 3)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair3_3_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair3_3_4
  have a20 := joinAt 12 8 20 rfl a12 spanM2S14N31Pair3_3_12
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair3_3_20
  exact (expandM2S14N31Pair3 3).trans a32

def pieceM2S14N31Pair3_4 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair3_4_0) partM2S14N31Pair3_4_1) partM2S14N31Pair3_4_3) partM2S14N31Pair3_4_5) partM2S14N31Pair3_4_8) partM2S14N31Pair3_4_12) partM2S14N31Pair3_4_16) partM2S14N31Pair3_4_18) partM2S14N31Pair3_4_21) partM2S14N31Pair3_4_28)

theorem eqM2S14N31Pair3_4 : chunkM2S14N31Pair3 4 = pieceM2S14N31Pair3_4 := by
  have a0 := startPack (subM2S14N31Pair3 4)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair3_4_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair3_4_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair3_4_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair3_4_5
  have a12 := joinAt 8 4 12 rfl a8 spanM2S14N31Pair3_4_8
  have a16 := joinAt 12 4 16 rfl a12 spanM2S14N31Pair3_4_12
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair3_4_16
  have a21 := joinAt 18 3 21 rfl a18 spanM2S14N31Pair3_4_18
  have a28 := joinAt 21 7 28 rfl a21 spanM2S14N31Pair3_4_21
  have a32 := joinAt 28 4 32 rfl a28 spanM2S14N31Pair3_4_28
  exact (expandM2S14N31Pair3 4).trans a32

def pieceM2S14N31Pair3_5 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair3_5_0) partM2S14N31Pair3_5_4) partM2S14N31Pair3_5_12) partM2S14N31Pair3_5_20)

theorem eqM2S14N31Pair3_5 : chunkM2S14N31Pair3 5 = pieceM2S14N31Pair3_5 := by
  have a0 := startPack (subM2S14N31Pair3 5)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair3_5_0
  have a12 := joinAt 4 8 12 rfl a4 spanM2S14N31Pair3_5_4
  have a20 := joinAt 12 8 20 rfl a12 spanM2S14N31Pair3_5_12
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair3_5_20
  exact (expandM2S14N31Pair3 5).trans a32

def pieceM2S14N31Pair3_6 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair3_6_0) partM2S14N31Pair3_6_2) partM2S14N31Pair3_6_4) partM2S14N31Pair3_6_8) partM2S14N31Pair3_6_12) partM2S14N31Pair3_6_17) partM2S14N31Pair3_6_21)

theorem eqM2S14N31Pair3_6 : chunkM2S14N31Pair3 6 = pieceM2S14N31Pair3_6 := by
  have a0 := startPack (subM2S14N31Pair3 6)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair3_6_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair3_6_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair3_6_4
  have a12 := joinAt 8 4 12 rfl a8 spanM2S14N31Pair3_6_8
  have a17 := joinAt 12 5 17 rfl a12 spanM2S14N31Pair3_6_12
  have a21 := joinAt 17 4 21 rfl a17 spanM2S14N31Pair3_6_17
  have a32 := joinAt 21 11 32 rfl a21 spanM2S14N31Pair3_6_21
  exact (expandM2S14N31Pair3 6).trans a32

def pieceM2S14N31Pair3_7 : Packet := (plus blank partM2S14N31Pair3_7_0)

theorem eqM2S14N31Pair3_7 : chunkM2S14N31Pair3 7 = pieceM2S14N31Pair3_7 := by
  have a0 := startPack (subM2S14N31Pair3 7)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair3_7_0
  exact (expandM2S14N31Pair3 7).trans a32

def pieceM2S14N31Pair3_8 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair3_8_0) partM2S14N31Pair3_8_1) partM2S14N31Pair3_8_3) partM2S14N31Pair3_8_5) partM2S14N31Pair3_8_8) partM2S14N31Pair3_8_10) partM2S14N31Pair3_8_13) partM2S14N31Pair3_8_17) partM2S14N31Pair3_8_21) partM2S14N31Pair3_8_28)

theorem eqM2S14N31Pair3_8 : chunkM2S14N31Pair3 8 = pieceM2S14N31Pair3_8 := by
  have a0 := startPack (subM2S14N31Pair3 8)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair3_8_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair3_8_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair3_8_3
  have a8 := joinAt 5 3 8 rfl a5 spanM2S14N31Pair3_8_5
  have a10 := joinAt 8 2 10 rfl a8 spanM2S14N31Pair3_8_8
  have a13 := joinAt 10 3 13 rfl a10 spanM2S14N31Pair3_8_10
  have a17 := joinAt 13 4 17 rfl a13 spanM2S14N31Pair3_8_13
  have a21 := joinAt 17 4 21 rfl a17 spanM2S14N31Pair3_8_17
  have a28 := joinAt 21 7 28 rfl a21 spanM2S14N31Pair3_8_21
  have a32 := joinAt 28 4 32 rfl a28 spanM2S14N31Pair3_8_28
  exact (expandM2S14N31Pair3 8).trans a32

def pieceM2S14N31Pair3_9 : Packet := (plus (plus (plus (plus blank partM2S14N31Pair3_9_0) partM2S14N31Pair3_9_4) partM2S14N31Pair3_9_9) partM2S14N31Pair3_9_16)

theorem eqM2S14N31Pair3_9 : chunkM2S14N31Pair3 9 = pieceM2S14N31Pair3_9 := by
  have a0 := startPack (subM2S14N31Pair3 9)
  have a4 := joinAt 0 4 4 rfl a0 spanM2S14N31Pair3_9_0
  have a9 := joinAt 4 5 9 rfl a4 spanM2S14N31Pair3_9_4
  have a16 := joinAt 9 7 16 rfl a9 spanM2S14N31Pair3_9_9
  have a32 := joinAt 16 16 32 rfl a16 spanM2S14N31Pair3_9_16
  exact (expandM2S14N31Pair3 9).trans a32

def pieceM2S14N31Pair3_10 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair3_10_0) partM2S14N31Pair3_10_2) partM2S14N31Pair3_10_4) partM2S14N31Pair3_10_8) partM2S14N31Pair3_10_11) partM2S14N31Pair3_10_16) partM2S14N31Pair3_10_20) partM2S14N31Pair3_10_28)

theorem eqM2S14N31Pair3_10 : chunkM2S14N31Pair3 10 = pieceM2S14N31Pair3_10 := by
  have a0 := startPack (subM2S14N31Pair3 10)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair3_10_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair3_10_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair3_10_4
  have a11 := joinAt 8 3 11 rfl a8 spanM2S14N31Pair3_10_8
  have a16 := joinAt 11 5 16 rfl a11 spanM2S14N31Pair3_10_11
  have a20 := joinAt 16 4 20 rfl a16 spanM2S14N31Pair3_10_16
  have a28 := joinAt 20 8 28 rfl a20 spanM2S14N31Pair3_10_20
  have a32 := joinAt 28 4 32 rfl a28 spanM2S14N31Pair3_10_28
  exact (expandM2S14N31Pair3 10).trans a32

def pieceM2S14N31Pair3_11 : Packet := (plus blank partM2S14N31Pair3_11_0)

theorem eqM2S14N31Pair3_11 : chunkM2S14N31Pair3 11 = pieceM2S14N31Pair3_11 := by
  have a0 := startPack (subM2S14N31Pair3 11)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair3_11_0
  exact (expandM2S14N31Pair3 11).trans a32

def pieceM2S14N31Pair3_12 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair3_12_0) partM2S14N31Pair3_12_2) partM2S14N31Pair3_12_4) partM2S14N31Pair3_12_7) partM2S14N31Pair3_12_12) partM2S14N31Pair3_12_17) partM2S14N31Pair3_12_24)

theorem eqM2S14N31Pair3_12 : chunkM2S14N31Pair3 12 = pieceM2S14N31Pair3_12 := by
  have a0 := startPack (subM2S14N31Pair3 12)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair3_12_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair3_12_2
  have a7 := joinAt 4 3 7 rfl a4 spanM2S14N31Pair3_12_4
  have a12 := joinAt 7 5 12 rfl a7 spanM2S14N31Pair3_12_7
  have a17 := joinAt 12 5 17 rfl a12 spanM2S14N31Pair3_12_12
  have a24 := joinAt 17 7 24 rfl a17 spanM2S14N31Pair3_12_17
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair3_12_24
  exact (expandM2S14N31Pair3 12).trans a32

def pieceM2S14N31Pair3_13 : Packet := (plus blank partM2S14N31Pair3_13_0)

theorem eqM2S14N31Pair3_13 : chunkM2S14N31Pair3 13 = pieceM2S14N31Pair3_13 := by
  have a0 := startPack (subM2S14N31Pair3 13)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair3_13_0
  exact (expandM2S14N31Pair3 13).trans a32

def pieceM2S14N31Pair3_14 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair3_14_0) partM2S14N31Pair3_14_3) partM2S14N31Pair3_14_8) partM2S14N31Pair3_14_16) partM2S14N31Pair3_14_24)

theorem eqM2S14N31Pair3_14 : chunkM2S14N31Pair3 14 = pieceM2S14N31Pair3_14 := by
  have a0 := startPack (subM2S14N31Pair3 14)
  have a3 := joinAt 0 3 3 rfl a0 spanM2S14N31Pair3_14_0
  have a8 := joinAt 3 5 8 rfl a3 spanM2S14N31Pair3_14_3
  have a16 := joinAt 8 8 16 rfl a8 spanM2S14N31Pair3_14_8
  have a24 := joinAt 16 8 24 rfl a16 spanM2S14N31Pair3_14_16
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair3_14_24
  exact (expandM2S14N31Pair3 14).trans a32

def pieceM2S14N31Pair3_15 : Packet := (plus blank partM2S14N31Pair3_15_0)

theorem eqM2S14N31Pair3_15 : chunkM2S14N31Pair3 15 = pieceM2S14N31Pair3_15 := by
  have a0 := startPack (subM2S14N31Pair3 15)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair3_15_0
  exact (expandM2S14N31Pair3 15).trans a32

def allM2S14N31Pair3 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Pair3_0) pieceM2S14N31Pair3_1) pieceM2S14N31Pair3_2) pieceM2S14N31Pair3_3) pieceM2S14N31Pair3_4) pieceM2S14N31Pair3_5) pieceM2S14N31Pair3_6) pieceM2S14N31Pair3_7) pieceM2S14N31Pair3_8) pieceM2S14N31Pair3_9) pieceM2S14N31Pair3_10) pieceM2S14N31Pair3_11) pieceM2S14N31Pair3_12) pieceM2S14N31Pair3_13) pieceM2S14N31Pair3_14) pieceM2S14N31Pair3_15)

theorem paidM2S14N31Pair3 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Pair3 := by
  have eq : combine chunkM2S14N31Pair3 16 = allM2S14N31Pair3 := by
    have a0 := startPack chunkM2S14N31Pair3
    have a1 := growAt 0 1 rfl a0 eqM2S14N31Pair3_0
    have a2 := growAt 1 2 rfl a1 eqM2S14N31Pair3_1
    have a3 := growAt 2 3 rfl a2 eqM2S14N31Pair3_2
    have a4 := growAt 3 4 rfl a3 eqM2S14N31Pair3_3
    have a5 := growAt 4 5 rfl a4 eqM2S14N31Pair3_4
    have a6 := growAt 5 6 rfl a5 eqM2S14N31Pair3_5
    have a7 := growAt 6 7 rfl a6 eqM2S14N31Pair3_6
    have a8 := growAt 7 8 rfl a7 eqM2S14N31Pair3_7
    have a9 := growAt 8 9 rfl a8 eqM2S14N31Pair3_8
    have a10 := growAt 9 10 rfl a9 eqM2S14N31Pair3_9
    have a11 := growAt 10 11 rfl a10 eqM2S14N31Pair3_10
    have a12 := growAt 11 12 rfl a11 eqM2S14N31Pair3_11
    have a13 := growAt 12 13 rfl a12 eqM2S14N31Pair3_12
    have a14 := growAt 13 14 rfl a13 eqM2S14N31Pair3_13
    have a15 := growAt 14 15 rfl a14 eqM2S14N31Pair3_14
    have a16 := growAt 15 16 rfl a15 eqM2S14N31Pair3_15
    exact a16
  rw [←eq]
  exact pairs_ok h (by decide) (by decide) V2_4 V2_5 V2_6 V2_7 (i:=3) (by decide) rowM2S14N31Pair3

end BookExtension.Flags
