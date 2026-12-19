import BookExtension.Intervals
import BookExtension.Moment2S14N31Pair7Part0
import BookExtension.Moment2S14N31Pair7Part1
import BookExtension.Moment2S14N31Pair7Part2
import BookExtension.Moment2S14N31Pair7Part3
import BookExtension.Moment2S14N31Pair7Part4
import BookExtension.Moment2S14N31Pair7Part5
import BookExtension.Moment2S14N31Pair7Part6
import BookExtension.Moment2S14N31Pair7Part7
import BookExtension.Moment2S14N31Pair7Part8
import BookExtension.Moment2S14N31Pair7Part9
import BookExtension.Moment2S14N31Pair7Part10
import BookExtension.Moment2S14N31Pair7Part11
import BookExtension.Moment2S14N31Pair7Part12
import BookExtension.Moment2S14N31Pair7Part13
import BookExtension.Moment2S14N31Pair7Part14
import BookExtension.Moment2S14N31Pair7Part15
import BookExtension.Moment2S14N31Pair7Part16
import BookExtension.Moment2S14N31Pair7Part17
import BookExtension.Moment2S14N31Pair7Part18
import BookExtension.Moment2S14N31Pair7Part19
import BookExtension.Moment2S14N31Pair7Part20
import BookExtension.Moment2S14N31Pair7Part21
import BookExtension.Moment2S14N31Pair7Part22
import BookExtension.Moment2S14N31Pair7Part23
import BookExtension.Moment2S14N31Pair7Part24
import BookExtension.Moment2S14N31Pair7Part25
import BookExtension.Moment2S14N31Pair7Part26
import BookExtension.Moment2S14N31Pair7Part27
import BookExtension.Moment2S14N31Pair7Part28
import BookExtension.Moment2S14N31Pair7Part29
import BookExtension.Moment2S14N31Pair7Part30
import BookExtension.Moment2S14N31Pair7Part31
import BookExtension.Moment2S14N31Pair7Part32
import BookExtension.Moment2S14N31Pair7Part33

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

private theorem expandM2S14N31Pair7 (i : ℕ) :
    chunkM2S14N31Pair7 i = combine (subM2S14N31Pair7 i) 32 := by
  unfold chunkM2S14N31Pair7 fourthGroup subM2S14N31Pair7
  rw [show (2:ℕ)^(4+1) = 32 by decide]

def pieceM2S14N31Pair7_0 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair7_0_0) partM2S14N31Pair7_0_1) partM2S14N31Pair7_0_3) partM2S14N31Pair7_0_5) partM2S14N31Pair7_0_9) partM2S14N31Pair7_0_17) partM2S14N31Pair7_0_20) partM2S14N31Pair7_0_24)

theorem eqM2S14N31Pair7_0 : chunkM2S14N31Pair7 0 = pieceM2S14N31Pair7_0 := by
  have a0 := startPack (subM2S14N31Pair7 0)
  have a1 := joinAt 0 1 1 rfl a0 spanM2S14N31Pair7_0_0
  have a3 := joinAt 1 2 3 rfl a1 spanM2S14N31Pair7_0_1
  have a5 := joinAt 3 2 5 rfl a3 spanM2S14N31Pair7_0_3
  have a9 := joinAt 5 4 9 rfl a5 spanM2S14N31Pair7_0_5
  have a17 := joinAt 9 8 17 rfl a9 spanM2S14N31Pair7_0_9
  have a20 := joinAt 17 3 20 rfl a17 spanM2S14N31Pair7_0_17
  have a24 := joinAt 20 4 24 rfl a20 spanM2S14N31Pair7_0_20
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair7_0_24
  exact (expandM2S14N31Pair7 0).trans a32

def pieceM2S14N31Pair7_1 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair7_1_0) partM2S14N31Pair7_1_2) partM2S14N31Pair7_1_4) partM2S14N31Pair7_1_8) partM2S14N31Pair7_1_16) partM2S14N31Pair7_1_20) partM2S14N31Pair7_1_24)

theorem eqM2S14N31Pair7_1 : chunkM2S14N31Pair7 1 = pieceM2S14N31Pair7_1 := by
  have a0 := startPack (subM2S14N31Pair7 1)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair7_1_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair7_1_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair7_1_4
  have a16 := joinAt 8 8 16 rfl a8 spanM2S14N31Pair7_1_8
  have a20 := joinAt 16 4 20 rfl a16 spanM2S14N31Pair7_1_16
  have a24 := joinAt 20 4 24 rfl a20 spanM2S14N31Pair7_1_20
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair7_1_24
  exact (expandM2S14N31Pair7 1).trans a32

def pieceM2S14N31Pair7_2 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair7_2_0) partM2S14N31Pair7_2_2) partM2S14N31Pair7_2_4) partM2S14N31Pair7_2_8) partM2S14N31Pair7_2_16) partM2S14N31Pair7_2_18) partM2S14N31Pair7_2_21)

theorem eqM2S14N31Pair7_2 : chunkM2S14N31Pair7 2 = pieceM2S14N31Pair7_2 := by
  have a0 := startPack (subM2S14N31Pair7 2)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair7_2_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair7_2_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair7_2_4
  have a16 := joinAt 8 8 16 rfl a8 spanM2S14N31Pair7_2_8
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair7_2_16
  have a21 := joinAt 18 3 21 rfl a18 spanM2S14N31Pair7_2_18
  have a32 := joinAt 21 11 32 rfl a21 spanM2S14N31Pair7_2_21
  exact (expandM2S14N31Pair7 2).trans a32

def pieceM2S14N31Pair7_3 : Packet := (plus blank partM2S14N31Pair7_3_0)

theorem eqM2S14N31Pair7_3 : chunkM2S14N31Pair7 3 = pieceM2S14N31Pair7_3 := by
  have a0 := startPack (subM2S14N31Pair7 3)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair7_3_0
  exact (expandM2S14N31Pair7 3).trans a32

def pieceM2S14N31Pair7_4 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair7_4_0) partM2S14N31Pair7_4_2) partM2S14N31Pair7_4_4) partM2S14N31Pair7_4_8) partM2S14N31Pair7_4_16) partM2S14N31Pair7_4_18) partM2S14N31Pair7_4_21)

theorem eqM2S14N31Pair7_4 : chunkM2S14N31Pair7 4 = pieceM2S14N31Pair7_4 := by
  have a0 := startPack (subM2S14N31Pair7 4)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair7_4_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair7_4_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair7_4_4
  have a16 := joinAt 8 8 16 rfl a8 spanM2S14N31Pair7_4_8
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair7_4_16
  have a21 := joinAt 18 3 21 rfl a18 spanM2S14N31Pair7_4_18
  have a32 := joinAt 21 11 32 rfl a21 spanM2S14N31Pair7_4_21
  exact (expandM2S14N31Pair7 4).trans a32

def pieceM2S14N31Pair7_5 : Packet := (plus blank partM2S14N31Pair7_5_0)

theorem eqM2S14N31Pair7_5 : chunkM2S14N31Pair7 5 = pieceM2S14N31Pair7_5 := by
  have a0 := startPack (subM2S14N31Pair7 5)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair7_5_0
  exact (expandM2S14N31Pair7 5).trans a32

def pieceM2S14N31Pair7_6 : Packet := (plus blank partM2S14N31Pair7_6_0)

theorem eqM2S14N31Pair7_6 : chunkM2S14N31Pair7 6 = pieceM2S14N31Pair7_6 := by
  have a0 := startPack (subM2S14N31Pair7 6)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair7_6_0
  exact (expandM2S14N31Pair7 6).trans a32

def pieceM2S14N31Pair7_7 : Packet := (plus blank partM2S14N31Pair7_7_0)

theorem eqM2S14N31Pair7_7 : chunkM2S14N31Pair7 7 = pieceM2S14N31Pair7_7 := by
  have a0 := startPack (subM2S14N31Pair7 7)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair7_7_0
  exact (expandM2S14N31Pair7 7).trans a32

def pieceM2S14N31Pair7_8 : Packet := (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair7_8_0) partM2S14N31Pair7_8_2) partM2S14N31Pair7_8_4) partM2S14N31Pair7_8_8) partM2S14N31Pair7_8_16) partM2S14N31Pair7_8_20)

theorem eqM2S14N31Pair7_8 : chunkM2S14N31Pair7 8 = pieceM2S14N31Pair7_8 := by
  have a0 := startPack (subM2S14N31Pair7 8)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair7_8_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair7_8_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair7_8_4
  have a16 := joinAt 8 8 16 rfl a8 spanM2S14N31Pair7_8_8
  have a20 := joinAt 16 4 20 rfl a16 spanM2S14N31Pair7_8_16
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair7_8_20
  exact (expandM2S14N31Pair7 8).trans a32

def pieceM2S14N31Pair7_9 : Packet := (plus (plus (plus blank partM2S14N31Pair7_9_0) partM2S14N31Pair7_9_5) partM2S14N31Pair7_9_20)

theorem eqM2S14N31Pair7_9 : chunkM2S14N31Pair7 9 = pieceM2S14N31Pair7_9 := by
  have a0 := startPack (subM2S14N31Pair7 9)
  have a5 := joinAt 0 5 5 rfl a0 spanM2S14N31Pair7_9_0
  have a20 := joinAt 5 15 20 rfl a5 spanM2S14N31Pair7_9_5
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair7_9_20
  exact (expandM2S14N31Pair7 9).trans a32

def pieceM2S14N31Pair7_10 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair7_10_0) partM2S14N31Pair7_10_2) partM2S14N31Pair7_10_4) partM2S14N31Pair7_10_9) partM2S14N31Pair7_10_20)

theorem eqM2S14N31Pair7_10 : chunkM2S14N31Pair7 10 = pieceM2S14N31Pair7_10 := by
  have a0 := startPack (subM2S14N31Pair7 10)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair7_10_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair7_10_2
  have a9 := joinAt 4 5 9 rfl a4 spanM2S14N31Pair7_10_4
  have a20 := joinAt 9 11 20 rfl a9 spanM2S14N31Pair7_10_9
  have a32 := joinAt 20 12 32 rfl a20 spanM2S14N31Pair7_10_20
  exact (expandM2S14N31Pair7 10).trans a32

def pieceM2S14N31Pair7_11 : Packet := (plus blank partM2S14N31Pair7_11_0)

theorem eqM2S14N31Pair7_11 : chunkM2S14N31Pair7 11 = pieceM2S14N31Pair7_11 := by
  have a0 := startPack (subM2S14N31Pair7 11)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair7_11_0
  exact (expandM2S14N31Pair7 11).trans a32

def pieceM2S14N31Pair7_12 : Packet := (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair7_12_0) partM2S14N31Pair7_12_2) partM2S14N31Pair7_12_4) partM2S14N31Pair7_12_8) partM2S14N31Pair7_12_17) partM2S14N31Pair7_12_24)

theorem eqM2S14N31Pair7_12 : chunkM2S14N31Pair7 12 = pieceM2S14N31Pair7_12 := by
  have a0 := startPack (subM2S14N31Pair7 12)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair7_12_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair7_12_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair7_12_4
  have a17 := joinAt 8 9 17 rfl a8 spanM2S14N31Pair7_12_8
  have a24 := joinAt 17 7 24 rfl a17 spanM2S14N31Pair7_12_17
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair7_12_24
  exact (expandM2S14N31Pair7 12).trans a32

def pieceM2S14N31Pair7_13 : Packet := (plus blank partM2S14N31Pair7_13_0)

theorem eqM2S14N31Pair7_13 : chunkM2S14N31Pair7 13 = pieceM2S14N31Pair7_13 := by
  have a0 := startPack (subM2S14N31Pair7 13)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair7_13_0
  exact (expandM2S14N31Pair7 13).trans a32

def pieceM2S14N31Pair7_14 : Packet := (plus blank partM2S14N31Pair7_14_0)

theorem eqM2S14N31Pair7_14 : chunkM2S14N31Pair7 14 = pieceM2S14N31Pair7_14 := by
  have a0 := startPack (subM2S14N31Pair7 14)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair7_14_0
  exact (expandM2S14N31Pair7 14).trans a32

def pieceM2S14N31Pair7_15 : Packet := (plus blank partM2S14N31Pair7_15_0)

theorem eqM2S14N31Pair7_15 : chunkM2S14N31Pair7 15 = pieceM2S14N31Pair7_15 := by
  have a0 := startPack (subM2S14N31Pair7 15)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair7_15_0
  exact (expandM2S14N31Pair7 15).trans a32

def allM2S14N31Pair7 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Pair7_0) pieceM2S14N31Pair7_1) pieceM2S14N31Pair7_2) pieceM2S14N31Pair7_3) pieceM2S14N31Pair7_4) pieceM2S14N31Pair7_5) pieceM2S14N31Pair7_6) pieceM2S14N31Pair7_7) pieceM2S14N31Pair7_8) pieceM2S14N31Pair7_9) pieceM2S14N31Pair7_10) pieceM2S14N31Pair7_11) pieceM2S14N31Pair7_12) pieceM2S14N31Pair7_13) pieceM2S14N31Pair7_14) pieceM2S14N31Pair7_15)

theorem paidM2S14N31Pair7 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Pair7 := by
  have eq : combine chunkM2S14N31Pair7 16 = allM2S14N31Pair7 := by
    have a0 := startPack chunkM2S14N31Pair7
    have a1 := growAt 0 1 rfl a0 eqM2S14N31Pair7_0
    have a2 := growAt 1 2 rfl a1 eqM2S14N31Pair7_1
    have a3 := growAt 2 3 rfl a2 eqM2S14N31Pair7_2
    have a4 := growAt 3 4 rfl a3 eqM2S14N31Pair7_3
    have a5 := growAt 4 5 rfl a4 eqM2S14N31Pair7_4
    have a6 := growAt 5 6 rfl a5 eqM2S14N31Pair7_5
    have a7 := growAt 6 7 rfl a6 eqM2S14N31Pair7_6
    have a8 := growAt 7 8 rfl a7 eqM2S14N31Pair7_7
    have a9 := growAt 8 9 rfl a8 eqM2S14N31Pair7_8
    have a10 := growAt 9 10 rfl a9 eqM2S14N31Pair7_9
    have a11 := growAt 10 11 rfl a10 eqM2S14N31Pair7_10
    have a12 := growAt 11 12 rfl a11 eqM2S14N31Pair7_11
    have a13 := growAt 12 13 rfl a12 eqM2S14N31Pair7_12
    have a14 := growAt 13 14 rfl a13 eqM2S14N31Pair7_13
    have a15 := growAt 14 15 rfl a14 eqM2S14N31Pair7_14
    have a16 := growAt 15 16 rfl a15 eqM2S14N31Pair7_15
    exact a16
  rw [←eq]
  exact pairs_ok h (by decide) (by decide) V2_4 V2_5 V2_6 V2_7 (i:=7) (by decide) rowM2S14N31Pair7

end BookExtension.Flags
