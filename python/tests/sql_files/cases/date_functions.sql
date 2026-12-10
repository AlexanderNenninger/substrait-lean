SELECT id, date_trunc('month', ordered_at) AS month, strftime(ordered_at, '%Y') AS year FROM orders
