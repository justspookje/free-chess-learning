const glyphs = {
  wk: "♔", wq: "♕", wr: "♖", wb: "♗", wn: "♘", wp: "♙",
  bk: "♚", bq: "♛", br: "♜", bb: "♝", bn: "♞", bp: "♟"
};
const files = "abcdefgh";
const initialBoard = () => [
  ["br", "bn", "bb", "bq", "bk", "bb", "bn", "br"],
  Array(8).fill("bp"), Array(8).fill(null), Array(8).fill(null),
  Array(8).fill(null), Array(8).fill(null), Array(8).fill("wp"),
  ["wr", "wn", "wb", "wq", "wk", "wb", "wn", "wr"]
];
let board = initialBoard();
let turn = "w";
let selected = null;
let legalMoves = [];
let history = [];
let sanHistory = [];
let lastMove = null;
let flipped = false;
let gameOver = false;
let view = "play";
let toastTimer;
let puzzleBoard;
let puzzleSolved = false;
let puzzleSelected = null;
let puzzleMoves = [];
let completedLessons = Number(localStorage.getItem("knight-school-lessons") || 0);

const boardElement = document.querySelector("#chessboard");
const moveList = document.querySelector("#move-list");
const statusElement = document.querySelector("#game-status");
const toastElement = document.querySelector("#toast");

function clonePosition(position) {
  return position.map(row => [...row]);
}

function inside(r, c) {
  return r >= 0 && r < 8 && c >= 0 && c < 8;
}

function colorOf(piece) {
  return piece ? piece[0] : null;
}

function squareName([r, c]) {
  return `${files[c]}${8 - r}`;
}

function positionOf(r, c) {
  return [r, c];
}

function findKing(position, color) {
  for (let r = 0; r < 8; r++) {
    for (let c = 0; c < 8; c++) {
      if (position[r][c] === `${color}k`) return [r, c];
    }
  }
  return null;
}

function isAttacked(position, r, c, byColor) {
  const pawnSourceRow = r + (byColor === "w" ? 1 : -1);
  for (const dc of [-1, 1]) {
    const pc = c + dc;
    if (inside(pawnSourceRow, pc) && position[pawnSourceRow][pc] === `${byColor}p`) return true;
  }
  const knightOffsets = [[-2, -1], [-2, 1], [-1, -2], [-1, 2], [1, -2], [1, 2], [2, -1], [2, 1]];
  for (const [dr, dc] of knightOffsets) {
    const nr = r + dr, nc = c + dc;
    if (inside(nr, nc) && position[nr][nc] === `${byColor}n`) return true;
  }
  for (const [dr, dc] of [[-1, -1], [-1, 1], [1, -1], [1, 1], [-1, 0], [1, 0], [0, -1], [0, 1]]) {
    let nr = r + dr, nc = c + dc, distance = 1;
    while (inside(nr, nc)) {
      const piece = position[nr][nc];
      if (piece) {
        if (colorOf(piece) === byColor) {
          const type = piece[1];
          if (distance === 1 && type === "k") return true;
          if ((dr === 0 || dc === 0) && (type === "q" || type === "r")) return true;
          if (dr !== 0 && dc !== 0 && (type === "q" || type === "b")) return true;
        }
        break;
      }
      nr += dr; nc += dc; distance++;
    }
  }
  return false;
}

function inCheck(position, color) {
  const king = findKing(position, color);
  return king ? isAttacked(position, king[0], king[1], color === "w" ? "b" : "w") : false;
}

function rawMoves(position, r, c, castle, enPassant) {
  const piece = position[r][c];
  if (!piece) return [];
  const color = colorOf(piece), type = piece[1], moves = [];
  const add = (nr, nc, extra = {}) => {
    if (!inside(nr, nc)) return false;
    const target = position[nr][nc];
    if (target && (colorOf(target) === color || target[1] === "k")) return false;
    moves.push({ from: [r, c], to: [nr, nc], ...extra });
    return !target;
  };
  if (type === "p") {
    const direction = color === "w" ? -1 : 1, start = color === "w" ? 6 : 1, final = color === "w" ? 0 : 7;
    if (inside(r + direction, c) && !position[r + direction][c]) {
      moves.push({ from: [r, c], to: [r + direction, c], promotion: r + direction === final });
      if (r === start && !position[r + direction * 2][c]) moves.push({ from: [r, c], to: [r + direction * 2, c], doublePawn: true });
    }
    for (const dc of [-1, 1]) {
      const nr = r + direction, nc = c + dc;
      if (!inside(nr, nc)) continue;
      if (position[nr][nc] && colorOf(position[nr][nc]) !== color && position[nr][nc][1] !== "k") {
        moves.push({ from: [r, c], to: [nr, nc], promotion: nr === final });
      } else if (enPassant && enPassant[0] === nr && enPassant[1] === nc) {
        moves.push({ from: [r, c], to: [nr, nc], enPassant: true });
      }
    }
  } else if (type === "n") {
    for (const [dr, dc] of [[-2, -1], [-2, 1], [-1, -2], [-1, 2], [1, -2], [1, 2], [2, -1], [2, 1]]) add(r + dr, c + dc);
  } else if (type === "b" || type === "r" || type === "q") {
    const dirs = [];
    if (type !== "r") dirs.push([-1, -1], [-1, 1], [1, -1], [1, 1]);
    if (type !== "b") dirs.push([-1, 0], [1, 0], [0, -1], [0, 1]);
    for (const [dr, dc] of dirs) {
      let nr = r + dr, nc = c + dc;
      while (inside(nr, nc)) {
        const keepGoing = add(nr, nc);
        if (!keepGoing) break;
        nr += dr; nc += dc;
      }
    }
  } else {
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (dr || dc) add(r + dr, c + dc);
    }
    const home = color === "w" ? 7 : 0, enemy = color === "w" ? "b" : "w";
    if (r === home && c === 4 && !inCheck(position, color)) {
      if (castle[`${color}K`] && !position[home][5] && !position[home][6] &&
          position[home][7] === `${color}r` && !isAttacked(position, home, 5, enemy) && !isAttacked(position, home, 6, enemy)) {
        moves.push({ from: [r, c], to: [home, 6], castle: "king" });
      }
      if (castle[`${color}Q`] && !position[home][1] && !position[home][2] && !position[home][3] &&
          position[home][0] === `${color}r` && !isAttacked(position, home, 3, enemy) && !isAttacked(position, home, 2, enemy)) {
        moves.push({ from: [r, c], to: [home, 2], castle: "queen" });
      }
    }
  }
  return moves;
}

function applyMove(position, move, castle, enPassant) {
  const next = clonePosition(position);
  const [fr, fc] = move.from, [tr, tc] = move.to;
  const piece = next[fr][fc];
  next[fr][fc] = null;
  next[tr][tc] = move.promotion ? `${piece[0]}q` : piece;
  if (move.enPassant) next[fr][tc] = null;
  if (move.castle === "king") {
    next[tr][5] = next[tr][7]; next[tr][7] = null;
  } else if (move.castle === "queen") {
    next[tr][3] = next[tr][0]; next[tr][0] = null;
  }
  const rights = { ...castle };
  if (piece[1] === "k") { rights[`${piece[0]}K`] = false; rights[`${piece[0]}Q`] = false; }
  if (piece[1] === "r" && fr === (piece[0] === "w" ? 7 : 0)) {
    if (fc === 0) rights[`${piece[0]}Q`] = false;
    if (fc === 7) rights[`${piece[0]}K`] = false;
  }
  const captured = position[tr][tc];
  if (captured?.[1] === "r" && tr === (captured[0] === "w" ? 7 : 0)) {
    if (tc === 0) rights[`${captured[0]}Q`] = false;
    if (tc === 7) rights[`${captured[0]}K`] = false;
  }
  const ep = move.doublePawn ? [(fr + tr) / 2, fc] : null;
  return { position: next, castle: rights, enPassant: ep };
}

function movesFor(position, r, c, castle, enPassant) {
  const piece = position[r][c];
  if (!piece) return [];
  return rawMoves(position, r, c, castle, enPassant).filter(move => {
    const next = applyMove(position, move, castle, enPassant);
    return !inCheck(next.position, colorOf(piece));
  });
}

let castleRights = { wK: true, wQ: true, bK: true, bQ: true };
let enPassantTarget = null;

function renderBoard(element, position, options = {}) {
  element.replaceChildren();
  const { selected: activeSquare = null, hints = [], last = null, checkColor = null, onClick, rotate = false } = options;
  for (let displayRow = 0; displayRow < 8; displayRow++) {
    for (let displayCol = 0; displayCol < 8; displayCol++) {
      const r = rotate ? 7 - displayRow : displayRow;
      const c = rotate ? 7 - displayCol : displayCol;
      const square = document.createElement("button");
      square.type = "button";
      square.className = `square ${(r + c) % 2 ? "dark" : "light"}`;
      square.setAttribute("role", "gridcell");
      square.setAttribute("aria-label", `${squareName([r, c])}${position[r][c] ? ` ${position[r][c][0] === "w" ? "white" : "black"} ${pieceName(position[r][c][1])}` : ""}`);
      if (activeSquare && activeSquare[0] === r && activeSquare[1] === c) square.classList.add("selected");
      if (last && ((last[0][0] === r && last[0][1] === c) || (last[1][0] === r && last[1][1] === c))) square.classList.add("last-move");
      if (checkColor && position[r][c] === `${checkColor}k`) square.classList.add("in-check");
      if ((c === 0) && !rotate) {
        const label = document.createElement("span");
        label.className = "square-label rank-label"; label.textContent = 8 - r; square.append(label);
      }
      if ((c === 7) && rotate) {
        const label = document.createElement("span");
        label.className = "square-label rank-label"; label.textContent = 8 - r; square.append(label);
      }
      if ((r === 7) && !rotate) {
        const label = document.createElement("span");
        label.className = "square-label file-label"; label.textContent = files[c]; square.append(label);
      }
      if ((r === 0) && rotate) {
        const label = document.createElement("span");
        label.className = "square-label file-label"; label.textContent = files[c]; square.append(label);
      }
      const piece = position[r][c];
      if (piece) {
        const span = document.createElement("span");
        span.className = `piece ${piece[0] === "w" ? "white" : "black"}`;
        span.textContent = glyphs[piece];
        span.setAttribute("aria-hidden", "true");
        square.append(span);
      }
      const move = hints.find(item => item.to[0] === r && item.to[1] === c);
      if (move) {
        const marker = document.createElement("span");
        marker.className = position[r][c] ? "legal-capture" : "legal-dot";
        marker.setAttribute("aria-hidden", "true"); square.append(marker);
      }
      square.addEventListener("click", () => onClick(r, c));
      element.append(square);
    }
  }
}

function pieceName(type) {
  return ({ k: "king", q: "queen", r: "rook", b: "bishop", n: "knight", p: "pawn" })[type];
}

function redraw() {
  renderBoard(boardElement, board, { selected, hints: legalMoves, last: lastMove, checkColor: inCheck(board, turn) ? turn : null, rotate: flipped, onClick: handleBoardClick });
  renderMoves();
  if (gameOver) return;
  const kingIsChecked = inCheck(board, turn);
  const anyMove = hasAnyLegalMove(board, turn);
  if (!anyMove) {
    gameOver = true;
    statusElement.textContent = kingIsChecked ? "Checkmate" : "Draw by stalemate";
    if (kingIsChecked && turn === "w") showToast("Maple wins this one. Ready for a rematch?");
    else showToast(kingIsChecked ? "You got it! Checkmate." : "A stalemate—well defended!");
    if (turn === "w" && kingIsChecked) recordGame();
    return;
  }
  statusElement.textContent = kingIsChecked ? "Check!" : turn === "w" ? "Your move" : "Maple is thinking";
}

function hasAnyLegalMove(position, color) {
  for (let r = 0; r < 8; r++) for (let c = 0; c < 8; c++) {
    if (colorOf(position[r][c]) === color && movesFor(position, r, c, castleRights, enPassantTarget).length) return true;
  }
  return false;
}

function handleBoardClick(r, c) {
  if (view === "puzzles") return handlePuzzleClick(r, c);
  if (view !== "play" || turn !== "w" || gameOver) return;
  const piece = board[r][c];
  if (selected) {
    const chosenMove = legalMoves.find(move => move.to[0] === r && move.to[1] === c);
    if (chosenMove) { commitMove(chosenMove); return; }
    if (piece?.[0] === "w") { selectSquare(r, c); return; }
    selected = null; legalMoves = []; redraw(); return;
  }
  if (piece?.[0] === "w") selectSquare(r, c);
}

function selectSquare(r, c) {
  selected = [r, c];
  legalMoves = movesFor(board, r, c, castleRights, enPassantTarget);
  redraw();
}

function notation(move, movingPiece, captured) {
  if (move.castle === "king") return "O-O";
  if (move.castle === "queen") return "O-O-O";
  const piece = movingPiece[1] === "p" ? (captured ? files[move.from[1]] : "") : glyphs[`w${movingPiece[1]}`];
  return `${piece}${captured || move.enPassant ? "×" : ""}${squareName(move.to)}${move.promotion ? "=Q" : ""}`;
}

function commitMove(move, record = true) {
  const movingPiece = board[move.from[0]][move.from[1]];
  const captured = board[move.to[0]][move.to[1]];
  const san = notation(move, movingPiece, captured);
  if (record) {
    history.push({ board: clonePosition(board), turn, castle: { ...castleRights }, enPassant: enPassantTarget, sanHistory: [...sanHistory], lastMove });
  }
  const result = applyMove(board, move, castleRights, enPassantTarget);
  board = result.position; castleRights = result.castle; enPassantTarget = result.enPassant;
  turn = turn === "w" ? "b" : "w";
  selected = null; legalMoves = []; lastMove = [move.from, move.to];
  sanHistory.push(san);
  redraw();
  if (turn === "b" && !gameOver) window.setTimeout(botMove, 500);
}

function botMove() {
  if (turn !== "b" || gameOver || view !== "play") return;
  const options = [];
  for (let r = 0; r < 8; r++) for (let c = 0; c < 8; c++) {
    if (colorOf(board[r][c]) === "b") options.push(...movesFor(board, r, c, castleRights, enPassantTarget));
  }
  if (!options.length) { redraw(); return; }
  const captures = options.filter(move => board[move.to[0]][move.to[1]] || move.enPassant);
  const pool = captures.length && Math.random() < .34 ? captures : options;
  commitMove(pool[Math.floor(Math.random() * pool.length)]);
}

function renderMoves() {
  if (!sanHistory.length) {
    moveList.innerHTML = '<div class="move-placeholder"><span class="placeholder-icon">♘</span><strong>Your first move is waiting.</strong><span>Tap a piece, then tap where it should go.</span></div>';
    return;
  }
  moveList.replaceChildren();
  for (let i = 0; i < sanHistory.length; i += 2) {
    const row = document.createElement("div");
    row.className = "move-row";
    const num = document.createElement("span"); num.className = "move-num"; num.textContent = `${i / 2 + 1}.`;
    const white = document.createElement("span"); white.className = "move-cell"; white.textContent = sanHistory[i];
    if (i === sanHistory.length - 1) white.classList.add("latest");
    row.append(num, white);
    if (sanHistory[i + 1]) {
      const black = document.createElement("span"); black.className = "move-cell"; black.textContent = sanHistory[i + 1];
      if (i + 1 === sanHistory.length - 1) black.classList.add("latest");
      row.append(black);
    }
    moveList.append(row);
  }
  moveList.scrollTop = moveList.scrollHeight;
}

function showToast(message) {
  toastElement.textContent = message;
  toastElement.classList.add("show");
  clearTimeout(toastTimer);
  toastTimer = window.setTimeout(() => toastElement.classList.remove("show"), 2600);
}

function newGame() {
  board = initialBoard(); turn = "w"; selected = null; legalMoves = []; history = []; sanHistory = []; lastMove = null;
  castleRights = { wK: true, wQ: true, bK: true, bQ: true }; enPassantTarget = null; gameOver = false;
  document.querySelector("#coach-card").classList.remove("hidden");
  document.querySelector("#coach-card p").textContent = "Every great game starts with a plan. Try moving the pawn in front of your king two squares forward.";
  redraw();
}

function recordGame() {
  const games = Number(localStorage.getItem("knight-school-games") || 0) + 1;
  localStorage.setItem("knight-school-games", String(games));
  updateProgress();
}

function updateProgress() {
  const done = Math.min(3, completedLessons);
  document.querySelector("#progress-value").textContent = `${done} of 3`;
  document.querySelector("#progress-bar").style.width = `${done / 3 * 100}%`;
}

function setView(nextView) {
  view = nextView;
  document.querySelectorAll(".nav-item").forEach(button => button.classList.toggle("active", button.dataset.view === nextView));
  document.querySelector("#play-view").classList.toggle("hidden", nextView !== "play");
  document.querySelector("#learn-view").classList.toggle("hidden", nextView !== "learn");
  document.querySelector("#puzzles-view").classList.toggle("hidden", nextView !== "puzzles");
  document.querySelector("#topbar-title").textContent = nextView === "play" ? "Practice game" : nextView === "learn" ? "Your learning path" : "Daily puzzles";
  document.querySelector("#page-title").innerHTML = nextView === "play" ? "A little practice.<br><span>A lot of progress.</span>" : nextView === "learn" ? "Learn" : "Solve";
  document.querySelector("#page-subtitle").textContent = nextView === "play" ? "Play a friendly game or learn something new. Your board is ready." : nextView === "learn" ? "Pick a lesson and learn at your own pace." : "Take a moment, spot the pattern, and make your move.";
  document.querySelector("#welcome-eyebrow").textContent = nextView === "play" ? "YOUR NEXT MOVE" : nextView === "learn" ? "YOUR LEARNING PATH" : "TODAY'S CHALLENGE";
  document.querySelector(".daily-progress").classList.toggle("hidden", nextView !== "play");
  if (nextView === "puzzles") renderPuzzle();
}

function lessonContent(topic) {
  return {
    pieces: "Your knight moves in an L: two squares in one direction, then one to the side. It’s the only piece that can hop over others.",
    center: "The four middle squares give your pieces room to move. A pawn to e4 or d4 is a great way to stake a claim.",
    safety: "Your king is precious. Develop your pieces, then castle to tuck your king behind a wall of pawns."
  }[topic];
}

function makePuzzle() {
  const pos = Array.from({ length: 8 }, () => Array(8).fill(null));
  pos[7][4] = "wk"; pos[0][4] = "bk";
  pos[4][3] = "wn"; pos[2][4] = "br"; pos[2][6] = "bq";
  pos[1][2] = "bp"; pos[1][5] = "bp"; pos[6][1] = "wp";
  return pos;
}

function renderPuzzle() {
  puzzleBoard = makePuzzle();
  puzzleSolved = false; puzzleSelected = null; puzzleMoves = [];
  const puzzleElement = document.querySelector("#puzzleboard");
  renderBoard(puzzleElement, puzzleBoard, { rotate: true, selected: puzzleSelected, hints: puzzleMoves, onClick: handlePuzzleClick });
  document.querySelector("#puzzle-feedback").textContent = "Select your knight and find a clever jump.";
}

function handlePuzzleClick(r, c) {
  if (view !== "puzzles" || puzzleSolved) return;
  const piece = puzzleBoard[r][c];
  if (puzzleSelected) {
    const isSolution = puzzleSelected[0] === 4 && puzzleSelected[1] === 3 && r === 3 && c === 5;
    if (isSolution) {
      puzzleBoard[3][5] = puzzleBoard[4][3]; puzzleBoard[4][3] = null;
      puzzleSolved = true;
      document.querySelector("#puzzle-feedback").textContent = "Brilliant! The knight attacks both the rook and queen.";
      completedLessons = Math.min(3, completedLessons + 1);
      localStorage.setItem("knight-school-lessons", String(completedLessons));
      updateProgress();
      showToast("Puzzle solved! That was a fork.");
    } else {
      document.querySelector("#puzzle-feedback").textContent = "Not quite. Look for a knight jump that attacks both pieces.";
    }
    puzzleSelected = null; puzzleMoves = [];
  } else if (piece === "wn") {
    puzzleSelected = [r, c]; puzzleMoves = [{ to: [3, 5] }, { to: [2, 2] }, { to: [6, 2] }];
  }
  renderBoard(document.querySelector("#puzzleboard"), puzzleBoard, { rotate: true, selected: puzzleSelected, hints: puzzleMoves, onClick: handlePuzzleClick });
}

document.querySelectorAll(".nav-item").forEach(button => button.addEventListener("click", () => setView(button.dataset.view)));
document.querySelector("#new-game-button").addEventListener("click", newGame);
document.querySelector("#play-again-button").addEventListener("click", newGame);
document.querySelector("#undo-button").addEventListener("click", () => {
  if (!history.length || (turn === "b" && !gameOver)) { if (turn === "b" && !gameOver) showToast("Wait for Maple to finish the move."); return; }
  const previous = turn === "w" ? (history.pop(), history.pop()) : history.pop();
  if (!previous) return;
  board = previous.board; turn = previous.turn; castleRights = previous.castle; enPassantTarget = previous.enPassant;
  sanHistory = previous.sanHistory; lastMove = previous.lastMove; selected = null; legalMoves = []; gameOver = false;
  redraw();
});
document.querySelector("#flip-button").addEventListener("click", () => { flipped = !flipped; redraw(); });
document.querySelector("#hint-button").addEventListener("click", () => {
  const tip = "A pawn to e4 opens a path for your bishop and queen, and helps control the center.";
  document.querySelector("#coach-card p").textContent = tip;
  const hint = movesFor(board, 6, 4, castleRights, enPassantTarget).find(move => move.to[0] === 4);
  if (hint && turn === "w" && sanHistory.length === 0) {
    selected = hint.from; legalMoves = [hint]; redraw();
  }
});
document.querySelector("#resign-button").addEventListener("click", () => {
  if (sanHistory.length) { gameOver = true; statusElement.textContent = "Game ended"; showToast("Game ended. A fresh start is one tap away."); }
  else showToast("Move a piece to get your game started.");
});
document.querySelector("#puzzle-reset").addEventListener("click", renderPuzzle);
document.querySelectorAll(".lesson-card").forEach(card => card.addEventListener("click", () => {
  const topic = card.dataset.lesson;
  card.querySelector(".lesson-start").textContent = "Completed ✓";
  const progress = card.querySelector(".lesson-progress i");
  progress.style.width = "100%";
  completedLessons = Math.min(3, completedLessons + 1);
  localStorage.setItem("knight-school-lessons", String(completedLessons));
  updateProgress();
  showToast(lessonContent(topic));
}));
document.querySelectorAll(".panel-tabs button").forEach(button => button.addEventListener("click", () => {
  document.querySelectorAll(".panel-tabs button").forEach(tab => tab.classList.toggle("selected", tab === button));
  if (button.dataset.panel === "chat") {
    document.querySelector("#coach-card").classList.remove("hidden");
    document.querySelector("#coach-card p").textContent = "Nice and steady! Try controlling the middle and getting your knights and bishops into the game.";
  } else {
    document.querySelector("#coach-card p").textContent = "Every great game starts with a plan. Try moving the pawn in front of your king two squares forward.";
  }
}));

updateProgress();
redraw();
